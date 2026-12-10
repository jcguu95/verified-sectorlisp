#!/usr/bin/env python3
"""Independent WAT type/format check only; not Lean compiler acceptance."""
from pathlib import Path
from wasm_engine import load_engine

root = Path(__file__).resolve().parents[1]
wasmtime = load_engine()
globals_ = ['heap_count', 'finish', 'fuel', 'steps', 'heap_limit', 'atom_limit',
            'cache', 'pending', 'scratch', 'static_hits', 'dynamic_hits']
header = '''(module
(type $node_type (func (param i32) (result i32)))
(import "sectorlisp" "read_key" (func $read_key_host (result i32)))
(import "sectorlisp" "write_byte" (func $write_byte (param i32)))
(import "sectorlisp" "event" (func $event (param i32 i32 i32 i32)))
(import "sectorlisp" "hit" (func $hit (param i32)))
(import "sectorlisp" "abort" (func $abort (param i32 i32)))
(memory (export "memory") 1 2048)
(table 0 funcref)
(global $initial_count i32 (i32.const 0))
'''
header += '\n'.join('(global $' + name + ' (mut i32) (i32.const 0))' for name in globals_)
body = '\n'.join((root / 'SlispCompiler/Wasm' / name).read_text()
                 for name in ['runtime-core.wat', 'runtime-io.wat'])
binary = wasmtime.wat2wasm(header + '\n' + body + '\n)')
wasmtime.Module(wasmtime.Engine(), binary)
print('PASS Wasmtime 39.0.0 runtime WAT syntax and instruction typing; compiler acceptance pending')
