"""Preserve the fast builtin table, then search all original name records."""
import hashlib

BASE_SHA256 = '0679bf231e798fba0bb2591eba604b67e5d989f0db18e7bb56733f90c9574d52'
REPAIRED_SHA256 = '2fca2f930861acf87e53770812472554bfa756c199e4ef1effc7aa278ac35f37'

def uint(data, position):
    value = shift = 0
    while True:
        byte = data[position]; position += 1
        value |= (byte & 127) << shift
        if byte < 128: return value, position
        shift += 7
        if shift > 35: raise ValueError('Oversized unsigned LEB')

def leb(value):
    output = bytearray()
    while value >= 128:
        output.append((value & 127) | 128); value >>= 7
    output.append(value)
    return bytes(output)

def repair(data):
    assert hashlib.sha256(data).hexdigest() == BASE_SHA256
    result, position, changed = data[:8], 8, []
    while position < len(data):
        kind = data[position]
        length, start = uint(data, position + 1)
        payload = data[start:start+length]; position = start+length
        if kind == 10:
            count, cursor = uint(payload, 0); bodies = []
            for index in range(count):
                length, start = uint(payload, cursor)
                body = payload[start:start+length]; cursor = start+length
                if index == 23:  # Five imports: native28 is body23.
                    old = bytes([65,222,3,33,2,2,64,3,64])
                    assert body.count(old) == 1
                    body = body.replace(old, bytes([65,0,33,2,2,64,3,64]))
                    changed.append({'function':28,'fallback_start_before':478,'fallback_start_after':0})
                bodies.append(leb(len(body))+body)
            assert cursor == len(payload)
            payload = leb(count)+b''.join(bodies)
        result += bytes([kind])+leb(len(payload))+payload
    assert len(changed) == 1 and position == len(data)
    assert hashlib.sha256(result).hexdigest() == REPAIRED_SHA256
    return result, changed
