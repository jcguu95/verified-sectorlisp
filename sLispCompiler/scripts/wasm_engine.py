"""Pinned, project-local Wasmtime loader and language-observation runner."""
import hashlib
import importlib.metadata
import json
import platform
import struct
import sys
import urllib.request
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VERSION = '39.0.0'
WHEELS = {
    ('Linux', 'x86_64'): (
        'bc5a9dfeeb692877bb5c38439e11253d1553a9d2631e8421552f9bba04af6360',
        'https://files.pythonhosted.org/packages/52/ca/eaa71d487fe87d342d26de5186587a31fc978ed42d8c44087cf45351b528/wasmtime-39.0.0-py3-none-manylinux1_x86_64.whl'),
    ('Darwin', 'arm64'): (
        '24525b09e077f67311310503b0e5d08d9887f4eb79ac1b9ffe5cb5c348f8a412',
        'https://files.pythonhosted.org/packages/9b/56/211bb7b1eeb949406854ae22d838d4ffab97e683958420dd08369394933b/wasmtime-39.0.0-py3-none-macosx_11_0_arm64.whl'),
}

_loaded_engine = None

def load_engine():
    global _loaded_engine
    if _loaded_engine is not None:
        return _loaded_engine
    key = platform.system(), platform.machine()
    digest, url = WHEELS[key]
    directory = ROOT / 'build' / ('wasmtime-' + key[0] + '-' + key[1])
    directory.mkdir(parents=True, exist_ok=True)
    wheel = directory / 'engine.whl'
    if not wheel.exists():
        with urllib.request.urlopen(url, timeout=60) as response:
            wheel.write_bytes(response.read())
    assert hashlib.sha256(wheel.read_bytes()).hexdigest() == digest, 'Wasmtime wheel hash mismatch'
    with zipfile.ZipFile(wheel) as archive:
        for name in archive.namelist():
            path = Path(name)
            assert not path.is_absolute() and '..' not in path.parts
        archive.extractall(directory)
    sys.path.insert(0, str(directory))
    import wasmtime
    assert importlib.metadata.version('wasmtime') == VERSION
    _loaded_engine = wasmtime
    return wasmtime

def render(heap, atoms, pointer, fuel=4096):
    if fuel == 0:
        raise ValueError('result rendering fuel exhausted')
    if pointer == 0:
        return 'NIL'
    if pointer < 32768:
        end = atoms.find(b'\0', pointer)
        if end < 0:
            raise ValueError('unterminated result name')
        return atoms[pointer:end].decode('latin-1') or '#<raw ' + str(pointer) + '>'
    assert pointer % 4 == 0
    index = (pointer - 32768) // 4
    head, tail = heap[index]
    return '(' + render(heap, atoms, head, fuel - 1) + ' . ' + render(heap, atoms, tail, fuel - 1) + ')'

def run(wat, metadata, settings=None, want_render=False, engine=None, write_byte=None):
    wasmtime = load_engine()
    if engine is None:
        config = wasmtime.Config()
        config.consume_fuel = True
        config.max_wasm_stack = 16 * 1024 * 1024
        engine = wasmtime.Engine(config)
    binary = bytes(wasmtime.wat2wasm(wat))
    module = wasmtime.Module(engine, binary)
    store = wasmtime.Store(engine)
    store.set_fuel(2000000000)
    keys = metadata['input']
    position = 0
    output, events, rules = [], [], []
    terminal = None
    i32 = wasmtime.ValType.i32()

    def read_key():
        nonlocal position
        if position == len(keys):
            return -1
        value = keys[position]
        position += 1
        return value

    def write(value):
        output.append(value)
        if write_byte is not None:
            write_byte(value)

    def event(caller, kind, a, b, c):
        memory = caller.get('memory')
        count = caller.get('heap_count').value(caller)
        for mutation in metadata['mutations']:
            if mutation['event'] != len(events):
                continue
            assert mutation['cell'] < count, 'mutation outside current heap'
            offset = 65536 + 8 * mutation['cell'] + (4 if mutation['cdr'] else 0)
            memory.write(caller, struct.pack('<I', mutation['value']), offset)
        events.append(['keyboard', a, b] if kind == 0 else ['teletype', a, b, c])

    def hit(index):
        name = metadata['rules'][index]
        if name not in rules:
            rules.insert(0, name)

    def abort(code, detail):
        nonlocal terminal
        terminal = metadata['errors'][code]
        if code in (4, 5, 6):
            terminal += ' ' + str(detail)
        raise wasmtime.Trap(terminal)

    imports = [
        wasmtime.Func(store, wasmtime.FuncType([], [i32]), read_key),
        wasmtime.Func(store, wasmtime.FuncType([i32], []), write),
        wasmtime.Func(store, wasmtime.FuncType([i32] * 4, []), event, access_caller=True),
        wasmtime.Func(store, wasmtime.FuncType([i32], []), hit),
        wasmtime.Func(store, wasmtime.FuncType([i32, i32], []), abort),
    ]
    instance = wasmtime.Instance(store, module, imports)
    exports = instance.exports(store)
    for key, value in (settings or {}).items():
        assert key in ('fuel', 'heap_limit', 'atom_limit', 'cache', 'pending')
        exports[key].set_value(store, value)
    result = None
    try:
        result = exports['run'](store) & 0xffffffff
    except wasmtime.Trap as error:
        if terminal is None:
            terminal = 'Wasm engine trap: ' + str(error)
    count = exports['heap_count'].value(store)
    memory = exports['memory']
    raw = bytes(memory.read(store, 65536, 65536 + 8 * count))
    heap = list(struct.iter_unpack('<II', raw))
    heap_bytes = [byte for head, tail in heap
                  for byte in struct.pack('<HH', head & 65535, tail & 65535)]
    atoms = bytes(memory.read(store, 0, 32768))
    snapshot = dict(status=terminal or 'exit', ax=result, cx=32768 + 4 * count,
                    bp=exports['cache'].value(store), heap=heap_bytes, data=list(atoms[:4096]),
                    events=events, keys=keys[position:], output=output,
                    steps=exports['steps'].value(store), finish=exports['finish'].value(store),
                    rules=rules, render=render(heap, atoms, result) if want_render and result is not None else None,
                    static_hits=exports['static_hits'].value(store),
                    dynamic_hits=exports['dynamic_hits'].value(store))
    store.close()
    return binary, snapshot

if __name__ == '__main__':
    wat_path, metadata_path, output_path = map(Path, sys.argv[1:])
    binary, observation = run(wat_path.read_text(), json.loads(metadata_path.read_text()), want_render=True)
    wat_path.with_suffix('.wasm').write_bytes(binary)
    output_path.write_text(json.dumps(observation, indent=2) + '\n')
    print(json.dumps(observation, indent=2))
