'use strict';
const fs = require('fs'), assert = require('assert'), crypto = require('crypto');
const {Worker} = require('worker_threads');
const {SectorLisp} = require('./interpreter.js');
const bytes = fs.readFileSync(__dirname+'/interpreter.wasm');
const module_ = new WebAssembly.Module(bytes), tests = [];
const fixtures = [{byte:188,tail:'',offset:55},{byte:234,tail:'7',offset:6},{byte:232,tail:'i',offset:74}];
for (const fixture of fixtures) for (const wrap of [0,1,2,3]) {
  const length=fixture.byte-1+256*wrap;
  const input='A'.repeat(length)+' '+fixture.tail+' ';
  const runtime=new SectorLisp(module_);
  const root=runtime.parse('(CONS (READ NIL) (READ NIL))');
  const value=runtime.evaluate(root,input);
  const view=new DataView(runtime.exports.memory.buffer), address=65536+2*(value-32768);
  assert.equal(view.getUint32(address,true),478);
  assert.equal(view.getUint32(address+4,true),fixture.offset);
  assert.equal(runtime.exports.finish.value,478+length+1);
  assert.equal(runtime.position,input.length);
  tests.push({byte:fixture.byte,wrap,firstTokenLength:length,expectedSecond:fixture.offset});
}
const bundle=fs.readFileSync(__dirname+'/worker-bundle.js','utf8');
const worker=new Worker(`const {parentPort}=require('worker_threads');globalThis.self=globalThis;globalThis.postMessage=data=>parentPort.postMessage(data);new Function('module',${JSON.stringify(bundle)})(undefined);parentPort.on('message',data=>globalThis.onmessage({data}));`,{eval:true});
const timer=setTimeout(()=>{worker.terminate();throw Error('Packaged initial-name regression timeout');},5000);
worker.once('message',async response=>{
  clearTimeout(timer);
  try {
    assert.equal(response.error,null);
    assert.equal(response.rendered,'('+'A'.repeat(187)+' . '+String.fromCharCode(188)+')');
    assert.deepEqual(response.remainingInput,[]);
    tests.push({packagedWorker:true,firstTokenLength:187,expectedSecond:55});
    const report={engine:process.version,wasm_sha256:crypto.createHash('sha256').update(bytes).digest('hex'),passed:tests.length,tests};
    fs.writeFileSync(__dirname+'/evidence/initial-names-test-report.json',JSON.stringify(report,null,2)+'\n');
    console.log('PASS',tests.length,'original initial-name / raw-cache regressions');
  } catch(error) {console.error(error);process.exitCode=1;}
  finally {await worker.terminate();}
});
worker.once('error',error=>{clearTimeout(timer);console.error(error);process.exitCode=1;});
worker.postMessage({id:1,source:'(CONS (READ NIL) (READ NIL))',input:'A'.repeat(187)+'  '});
