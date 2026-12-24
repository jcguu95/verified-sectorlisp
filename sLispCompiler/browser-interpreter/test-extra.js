'use strict';
const fs=require('fs'),assert=require('assert'),{Worker}=require('worker_threads'),{SectorLisp,sourceText}=require('./interpreter.js');
const module_=new WebAssembly.Module(fs.readFileSync(__dirname+'/interpreter.wasm'));const tests=[];
function test(name,fn){fn();tests.push(name);}
function execute(source,input='',options={}){const r=new SectorLisp(module_,options);const root=r.parse(source,!!options.program);const value=r.evaluate(root,input);return {r,value,render:r.render(value,true)};}
test('new program not in corpus',()=>assert.equal(execute('(CONS (QUOTE BRANDNEW) (QUOTE SYMBOL))').render,'(BRANDNEW . SYMBOL)'));
test('source / READ stream isolation',()=>{const x=execute('(READ)','OTHER ');assert.equal(x.render,'OTHER');assert.deepEqual(x.r.output,[79,84,72,69,82,32]);});
test('EOF remains explicit',()=>assert.throws(()=>execute('(READ)','ABC'),/EOF during READ/));
test('source parentheses',()=>assert.throws(()=>execute('(QUOTE A'),/closing parenthesis/));
test('source extra forms',()=>assert.throws(()=>execute('NIL NIL'),/one source expression/));
test('source Unicode rejected',()=>assert.throws(()=>execute('(QUOTE 中文)'),/ASCII/));
test('READ Unicode rejected',()=>assert.throws(()=>execute('(READ)','中文 '),/ASCII/));
test('PROGRAM disabled by default',()=>assert.throws(()=>execute('(PROGRAM () NIL)'),/unbound/));
test('PROGRAM explicitly enabled',()=>assert.equal(execute('(PROGRAM ((ID (X) X)) (ID (QUOTE A)))','',{program:true}).render,'A'));
test('fuel zero',()=>assert.throws(()=>execute('NIL','',{fuel:0}),/fuel exhausted/));
test('heap zero',()=>assert.throws(()=>execute('(QUOTE A)','',{heap_limit:0}),/heap capacity exhausted/));
test('atom bound',()=>assert.throws(()=>execute('(QUOTE UNIQUEATOM)','',{atom_limit:478}),/atom storage exhausted/));
test('invalid resource settings',()=>assert.throws(()=>new SectorLisp(module_,{heap_limit:-1}),/Invalid heap_limit/));
test('source size bound',()=>assert.throws(()=>sourceText('A'.repeat(65537)),/65536/));
test('depth bound',()=>assert.throws(()=>sourceText('('.repeat(258)+'NIL'+')'.repeat(258)),/nesting/));
test('fresh instance reset',()=>{execute('(QUOTE OLD)');assert.equal(execute('(QUOTE NEW)').render,'NEW');});
test('GC copies shared new cells',()=>assert.equal(execute('((LAMBDA (Y) (EQ (CAR Y) (CDR Y))) ((LAMBDA (X) (CONS X X)) (CONS (QUOTE A) NIL)))').render,'NIL'));
test('old aliases keep identity',()=>assert.equal(execute('((LAMBDA (X) (EQ X X)) (QUOTE (A)))').render,'T'));
const bundle=fs.readFileSync(__dirname+'/worker-bundle.js','utf8');
function worker(){return new Worker(`const {parentPort}=require('worker_threads');globalThis.self=globalThis;globalThis.postMessage=data=>parentPort.postMessage(data);new Function('module',${JSON.stringify(bundle)})(undefined);parentPort.on('message',data=>globalThis.onmessage({data}));`,{eval:true});}
async function callWorker(data){const w=worker();try{return await new Promise((resolve,reject)=>{const timer=setTimeout(()=>reject(Error('worker timeout')),5000);w.once('message',r=>{clearTimeout(timer);resolve(r);});w.once('error',e=>{clearTimeout(timer);reject(e);});w.postMessage(data);});}finally{await w.terminate();}}
(async()=>{
 let r=await callWorker({id:1,source:'(CONS (QUOTE HELLO) (QUOTE WORLD))'});assert.equal(r.rendered,'(HELLO . WORLD)');assert.equal(r.error,null);tests.push('packaged Worker executes dynamic source');
 r=await callWorker({id:2,source:'(PRINT (READ))',input:'(A B) '});assert.equal(r.error,null);assert.equal(String.fromCharCode(...r.output),'(A B) (A B)');tests.push('packaged Worker READ / PRINT');
 r=await callWorker({id:3,source:'(QUOTE A',input:''});assert.match(r.error,/closing parenthesis/);tests.push('packaged Worker errors');
 const w=worker();w.postMessage({id:4,source:'(PROGRAM ((LOOP () (LOOP))) (LOOP))',program:true,fuel:10000000});await w.terminate();tests.push('Worker terminate releases execution');
 r=await callWorker({id:5,source:'NIL'});assert.equal(r.rendered,'NIL');tests.push('fresh Worker after stop');
 const html=fs.readFileSync(__dirname+'/sectorlisp.html','utf8');assert(!html.includes('src="'));assert(!html.includes('fetch('));assert(html.includes('worker.terminate()'));tests.push('single-file package has no external scripts or fetch');
 fs.writeFileSync(__dirname+'/evidence/extra-test-report.json',JSON.stringify({engine:process.version,passed:tests.length,tests},null,2)+'\n');console.log('PASS',tests.length,'resource / host / packaged Worker tests');
})().catch(e=>{console.error(e);process.exitCode=1;});
