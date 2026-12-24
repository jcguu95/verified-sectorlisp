'use strict';
const fs=require('fs'),assert=require('assert'),{SectorLisp}=require('./interpreter.js');
const cases=[];
for(const [label,file] of [['old','../../wasm-interpreter-proof/evidence/legacy-interpreter-4612.wasm'],['candidate','interpreter.wasm']]) {
 const module_=new WebAssembly.Module(fs.readFileSync(__dirname+'/'+file));
 const r=new SectorLisp(module_);r.exports.memory.grow(1);const view=new DataView(r.exports.memory.buffer);
 view.setUint16(0,20,true);view.setUint16(2,0,true);
 view.setUint16(20,32768,true);view.setUint16(22,10,true);
 view.setUint16(10,0,true);view.setUint16(12,0,true);
 for(const [i,p,q] of [[0,12,32772],[1,4,0],[2,18,0]]){view.setUint32(65536+8*i,p,true);view.setUint32(65540+8*i,q,true);}
 r.exports.heap_count.value=3;let result=null,error=null;
 try{result=r.evaluate(32776);}catch(e){error=e.message;}
 cases.push({label,result,error,steps:r.exports.steps.value,dynamic:r.exports.dynamic_hits.value,rules:r.rules,output:r.output,events:r.events});
}
assert.match(cases[0].error,/no COND clause selected/);
assert.equal(cases[1].error,null);assert.equal(cases[1].result,0);assert.equal(cases[1].steps,4);
assert.deepEqual(cases[1].output,[]);assert.deepEqual(cases[1].events,[]);
fs.writeFileSync(__dirname+'/evidence/guard-repair-regression.json',JSON.stringify({scope:'Explicit seeded memory from the Lean source counterexample; not browser-initial-state reachability',cases},null,2)+'\n');console.log(JSON.stringify(cases));
