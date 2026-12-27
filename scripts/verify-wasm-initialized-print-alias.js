'use strict';
const fs = require('fs'), crypto = require('crypto'), path = require('path'), assert = require('assert');
// Run only on an authorized OD using the existing shipped module and Node.
// A fresh output directory prevents replaying a completed or UNKNOWN job.
const repo = path.resolve(__dirname,'..');
assert(process.argv.length===3,'usage: node scripts/verify-wasm-initialized-print-alias.js <fresh-output-directory>');
const root = path.resolve(process.argv[2]);
fs.mkdirSync(root); 
const runtimePath = path.join(repo,'sLispCompiler/browser-interpreter');
const receipt = path.join(root,'wasm-initialized-alias-runtime-receipt.json');
assert(!fs.existsSync(receipt),'existing receipt: inspect without replay');
const hash = data => crypto.createHash('sha256').update(data).digest('hex');
const record = {state:'running',pid:process.pid,started_at:Date.now()/1000,cases:[]};
const save = () => fs.writeFileSync(receipt,JSON.stringify(record,null,2)+'\n');
try {
 save();
 const bytes = fs.readFileSync(path.join(runtimePath,'interpreter.wasm'));
 const lean = fs.readFileSync(path.join(repo,'wasm-interpreter-proof/SectorLispWasm/RepairedImage.lean'),'utf8');
 const match = lean.match(/def bytes : ByteArray := ⟨#\[([\d,]+)\]⟩/);
 assert(match,'exact Lean byte array');
 const proofBytes = Buffer.from(match[1].split(',').map(Number));
 assert(bytes.equals(proofBytes));assert.equal(bytes.length,4603);
 assert.equal(hash(bytes),'2fca2f930861acf87e53770812472554bfa756c199e4ef1effc7aa278ac35f37');
 record.module_sha256=hash(bytes);record.wrapper_sha256=hash(fs.readFileSync(path.join(runtimePath,'interpreter.js')));record.engine=process.version;record.proof_image_bytes_equal=true;save();
 const {SectorLisp,sourceText} = require(path.join(runtimePath,'interpreter.js'));
 const module_ = new WebAssembly.Module(bytes);
 const tree = leaves => leaves===1 ? 'A' : '('+tree(Math.floor(leaves/2))+' '+tree(leaves-Math.floor(leaves/2))+')';
 for(const leaves of [8,5000]) {
  const input='(ATOM (PRINT (QUOTE EQ)) (QUOTE '+tree(leaves)+'))';
  const prepared=sourceText(input);
  const dir=path.join(root,'wasm-initialized-alias-'+leaves);fs.mkdirSync(dir);
  fs.writeFileSync(path.join(dir,'source.lisp'),input+'\n');
  const runtime = new SectorLisp(module_);
  const item={leaves,source_length:input.length,prepared_length:prepared.length,source_sha256:hash(Buffer.from(input)),phase:'parse',fuel_before:runtime.exports.fuel.value,heap_limit:runtime.exports.heap_limit.value,atom_limit:runtime.exports.atom_limit.value};
  record.cases.push(item);save();
  const parsedRoot=runtime.parse(input);
  const count=runtime.exports.heap_count.value;
  const view=new DataView(runtime.exports.memory.buffer),heap=[];
  for(let a=0;a<count;a++)heap.push([view.getUint32(65536+8*a,true),view.getUint32(65540+8*a,true)]);
  const parsed={root:parsedRoot,heap_count:count,heap,finish:runtime.exports.finish.value,cache:runtime.exports.cache.value,pending:runtime.exports.pending.value,steps:runtime.exports.steps.value,fuel:runtime.exports.fuel.value,position:runtime.position,source_output:runtime.sourceOutput,source_events:runtime.sourceEvents};
  fs.writeFileSync(path.join(dir,'parsed.json'),JSON.stringify(parsed)+'\n');
  item.parsed_root=parsedRoot;item.parsed_heap_count=count;item.parse_steps=parsed.steps;item.fuel_after_parse=parsed.fuel;item.parse_consumed=parsed.position;
  // Offset6 is a legacy non-ASCII record, not the initialized EQ spelling.
  item.eq_raw_bytes=Array.from(new Uint8Array(runtime.exports.memory.buffer,6,3));
  item.eq_symbol47_bytes=Array.from(new Uint8Array(runtime.exports.memory.buffer,47,2));
  assert.deepEqual(item.eq_symbol47_bytes,[69,81]);
  item.alias_cell_allocated=9088<count;item.alias_cell=heap[9088]||null;item.phase='evaluate';save();
  const result=runtime.evaluate(parsedRoot,'');
  const terminal={result,heap_count:runtime.exports.heap_count.value,finish:runtime.exports.finish.value,cache:runtime.exports.cache.value,pending:runtime.exports.pending.value,steps:runtime.exports.steps.value,fuel:runtime.exports.fuel.value,position:runtime.position,remaining_keys:runtime.keys.slice(runtime.position),output:runtime.output,events:runtime.events,rules:runtime.rules};
  fs.writeFileSync(path.join(dir,'terminal.json'),JSON.stringify(terminal)+'\n');
  Object.assign(item,{phase:'complete',state:'passed',result,rendered:runtime.render(result),evaluation_steps:terminal.steps-parsed.steps,fuel_remaining:terminal.fuel,output:terminal.output,events:terminal.events,final_heap_count:terminal.heap_count,remaining_keys:terminal.remaining_keys,artifact_dir:dir});save();
  assert.equal(result,4);assert.deepEqual(terminal.output,[69,81]);assert(terminal.fuel>0);
  assert.equal(terminal.steps-parsed.steps,20);
  assert.equal(item.heap_limit,1000000);assert.equal(item.atom_limit,32768);assert.equal(item.fuel_before,1000000);
  assert.equal(parsed.cache,0);assert.equal(parsed.pending,0);assert.equal(parsed.position,prepared.length);
  assert.equal(terminal.heap_count,count);assert.deepEqual(terminal.remaining_keys,[]);
  for(const pair of heap) for(const word of pair) {
   assert(word<32768 || ((word-32768)%4===0 && (word-32768)/4<count),'valid allocated typed field');
  }
  if(leaves===5000) {
   assert.equal(count,10007);assert.equal(parsedRoot,72792);assert.equal(parsed.finish,480);
   assert.equal(prepared.length,20032);assert.equal(parsed.steps,55057);assert.equal(parsed.fuel,944943);
   const shell={0:[47,0],1:[12,32768],2:[32772,0],3:[28,32776],
    10002:[72772,0],10003:[12,72776],10004:[72780,0],10005:[32780,72784],10006:[50,72788]};
   for(const [address,pair] of Object.entries(shell)) assert.deepEqual(heap[Number(address)],pair);
  }
 }
 assert(record.cases[1].parsed_heap_count>9088);assert(record.cases[1].prepared_length<32768);
 record.state='passed';record.phase='complete';record.finished_at=Date.now()/1000;
 record.scope='Actual initialized shipped WASM/wrapper execution, without seed or mutations. This is not yet a Lean original-source whole-program counterexample.';save();
 console.log(JSON.stringify(record,null,2));
} catch(error) {record.state='failed';record.error=error.stack;record.finished_at=Date.now()/1000;save();console.error(error.stack);process.exitCode=1;}
