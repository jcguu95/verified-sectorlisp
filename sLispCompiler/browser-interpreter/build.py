#!/usr/bin/env python3
"""Expose the existing generic WAT runtime, without a new toolchain dependency.

The sealed NIL module has no compiled expression entries. Only the export
section is extended; instruction, memory and data sections are byte-identical.
"""
from pathlib import Path
import hashlib,json,tarfile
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
def main():
 archive=ROOT.parent/'evidence/wasm-acceptance-01-artifacts.tar.gz';assert hashlib.sha256(archive.read_bytes()).hexdigest()==ARCHIVE_SHA
 with tarfile.open(archive) as t:
  base=t.extractfile('build/wasm-results/full-nil_lisp.wasm').read()
  wat=t.extractfile('build/wasm-results/full-nil_lisp.wat').read().decode()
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
 (ROOT/'interpreter.wat').write_text(wat);(ROOT/'interpreter.wasm').write_bytes(result)
 receipt=dict(base_archive_sha256=ARCHIVE_SHA,base_module_sha256=hashlib.sha256(base).hexdigest(),module_sha256=hashlib.sha256(result).hexdigest(),bytes=len(result),unchanged_sections=checks,exports=exports)
 (ROOT/'evidence/build.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
