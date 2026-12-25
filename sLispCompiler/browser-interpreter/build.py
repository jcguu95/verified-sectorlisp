#!/usr/bin/env python3
"""Expose the existing generic WAT runtime, without a new toolchain dependency.

The sealed NIL module has no compiled expression entries. The export section is extended and Evcon's source-incompatible require15 is removed.
Native28 also searches the original NUL-delimited image from offset zero after
the fast builtin table misses. All other bodies, memory, data and tables are preserved.
"""
from pathlib import Path
import argparse,hashlib,json,tarfile
ROOT=Path(__file__).resolve().parent
ARCHIVE_SHA='6918d973aaa94ca0894096345a47d125fc8018f15aa1154b318b458fbb71e389'
def leb(n):
 out=bytearray()
 while n>=128:out.append((n&127)|128);n>>=7
 out.append(n);return bytes(out)
def uint(data,pos):
 value=shift=0
 while True:
  byte=data[pos];pos+=1;value|=(byte&127)<<shift
  if not byte&128:return value,pos
  shift+=7
  if shift>35:raise ValueError('oversized integer')
def string(data,pos):
 n,pos=uint(data,pos);return data[pos:pos+n].decode(),pos+n
def sections(data):
 assert data[:8]==b'\0asm\1\0\0\0';pos=8
 while pos<len(data):
  kind=data[pos];n,start=uint(data,pos+1);yield kind,data[start:start+n];pos=start+n
 assert pos==len(data)
def repair_evcon(base):
 result=base[:8];changed=[]
 for kind,payload in sections(base):
  if kind==10:
   count,pos=uint(payload,0);bodies=[]
   for index in range(count):
    length,start=uint(payload,pos);body=payload[start:start+length];pos=start+length
    if index==13:  # Five host imports, so native body13 is function18 Evcon.
     assert body[:5]==bytes([1,4,127,16,6])
     assert body[5:13]==bytes([32,0,65,15,65,0,16,5])
     body=body[:5]+body[13:];changed.append(dict(function=18,removed_bytes=8))
    bodies.append(leb(len(body))+body)
   assert pos==len(payload);payload=leb(count)+b''.join(bodies)
  result+=bytes([kind])+leb(len(payload))+payload
 assert len(changed)==1
 return result,changed
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--archive',type=Path,default=ROOT.parent/'evidence/wasm-acceptance-01-artifacts.tar.gz',help='Sealed runtime archive, retained outside Git after evidence cleanup')
 archive=parser.parse_args().archive
 assert hashlib.sha256(archive.read_bytes()).hexdigest()==ARCHIVE_SHA
 with tarfile.open(archive) as t:
  base=t.extractfile('build/wasm-results/full-nil_lisp.wasm').read()
  wat=t.extractfile('build/wasm-results/full-nil_lisp.wat').read().decode()
 sealed_base_sha256=hashlib.sha256(base).hexdigest()
 base,repairs=repair_evcon(base)
 guard="  (call $require (local.get $clauses) (i32.const 15) (i32.const 0))\n"
 assert wat.count(guard)==1;wat=wat.replace(guard,"")
 names={}
 for kind,payload in sections(base):
  if kind!=0:continue
  label,pos=string(payload,0)
  if label!='name':continue
  while pos<len(payload):
   subkind=payload[pos];length,start=uint(payload,pos+1);end=start+length
   if subkind==1:
    count,p=uint(payload,start)
    for _ in range(count):index,p=uint(payload,p);label,p=string(payload,p);names[label]=index
   pos=end
 exports={'read':'read_value','evaluate':'eval'}
 added=b''.join(leb(len(label))+label.encode()+b'\0'+leb(names[fn]) for label,fn in exports.items())
 result=base[:8];checks=[]
 for kind,payload in sections(base):
  old=payload
  if kind==7:
   count,pos=uint(payload,0);payload=leb(count+len(exports))+payload[pos:]+added
  else:checks.append({'section':kind,'sha256':hashlib.sha256(old).hexdigest()})
  result+=bytes([kind])+leb(len(payload))+payload
 # Confirm the complete WAT bodies are the very files requested by the owner.
 for name in ['core','io']:
  source=ROOT.parent/'SlispCompiler/Wasm'/('runtime-'+name+'.wat');body=source.read_text();assert body in wat
 wat=wat.rstrip();assert wat.endswith(')')
 wat=wat[:-1]+''.join('\n(export "'+label+'" (func $'+fn+'))' for label,fn in exports.items())+'\n)\n'
 assert hashlib.sha256(result).hexdigest()=='0679bf231e798fba0bb2591eba604b67e5d989f0db18e7bb56733f90c9574d52'
 from repair_initial_names import repair
 result,name_repairs=repair(result);repairs+=name_repairs
 checks=[entry for entry in checks if entry['section']!=10]
 name_entry='(local.set $offset (i32.const 478))';assert wat.count(name_entry)==1
 wat=wat.replace(name_entry,'(local.set $offset (i32.const 0))')
 (ROOT/'interpreter.wat').write_text(wat);(ROOT/'interpreter.wasm').write_bytes(result)
 receipt=dict(base_archive_sha256=ARCHIVE_SHA,sealed_base_sha256=sealed_base_sha256,runtime_repairs=repairs,base_module_sha256=hashlib.sha256(base).hexdigest(),module_sha256=hashlib.sha256(result).hexdigest(),bytes=len(result),unchanged_sections=checks,exports=exports)
 (ROOT/'evidence').mkdir(exist_ok=True)
 (ROOT/'evidence/build.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
