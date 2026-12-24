'use strict';
const fs=require('fs'),assert=require('assert'),{SectorLisp}=require('./interpreter.js');
const module_=new WebAssembly.Module(fs.readFileSync(__dirname+'/interpreter.wasm'));
const corpus=JSON.parse(fs.readFileSync(__dirname+'/evidence/corpus.json'));
const fields=['status','ax','cx','bp','heap','data','events','keys','output','finish','steps','rules','render'];
const failures=[],covered=new Set();let seedPassed=0,livePassed=0;
for(const {request:r,metadata:m,expected:e} of corpus) {
 const runtime=new SectorLisp(module_);runtime.seed(m);let result=null,status='exit';
 try{result=runtime.evaluate(m.root);}catch(error){status=error.message;}
 const observed=runtime.snapshot(result,status,r.result!=null,m.rules);
 const different=fields.filter(key=>JSON.stringify(observed[key])!==JSON.stringify(e[key]));
 observed.rules.forEach(x=>covered.add(x));
 if(different.length)failures.push({name:r.name,mode:'seed',different,details:Object.fromEntries(different.map(k=>[k,{expected:e[k],actual:observed[k]}]))});else seedPassed++;
 if(r.rootFn!=null||r.mutations?.length)continue;
 const direct=new SectorLisp(module_);let value=null,terminal='exit';
 try{const root=direct.parse(r.expression.replace(/\\n/g,'\n'),true);value=direct.evaluate(root,r.input||'');}catch(error){terminal=error.message;}
 // Live parsing has different allocation/name addresses and consumes its own
 // fuel; compare observable values, program I/O and termination, not offsets.
 const dif=[];if(terminal!==e.status)dif.push('status');
 if(JSON.stringify(direct.output)!==JSON.stringify(e.output))dif.push('output');
 if(JSON.stringify(direct.events)!==JSON.stringify(e.events))dif.push('events');
 if(JSON.stringify(direct.keys.slice(direct.position))!==JSON.stringify(e.keys))dif.push('keys');
 let rendered=null;
 if(r.result!=null&&value!==null)try{rendered=direct.render(value);}catch(err){dif.push('render-error');}
 if(r.result!=null&&rendered!==e.render)dif.push('render');
 if(dif.length)failures.push({name:r.name,mode:'live',different:dif,status:terminal,expectedStatus:e.status,render:rendered,expectedRender:e.render,output:direct.output,expectedOutput:e.output});else livePassed++;
}
const report={engine:process.version,seedCases:corpus.length,seedPassed,liveCases:corpus.filter(x=>x.request.rootFn==null&&!x.request.mutations?.length).length,livePassed,rules:[...covered].sort(),failures};
fs.writeFileSync(__dirname+'/evidence/test-report.json',JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify({...report,failures:failures.slice(0,8)},null,2));assert.equal(failures.length,0);
