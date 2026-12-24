/* Exercise the exact inline UI with a DOM shim and real Node Workers.
   This verifies interaction logic, not Chrome/Firefox layout or file policy. */
'use strict';
const fs=require('fs'),vm=require('vm'),assert=require('assert'),{Worker}=require('worker_threads');
const html=fs.readFileSync(__dirname+'/sectorlisp.html','utf8');
const code=html.match(/<script id="app">([\s\S]*?)<\/script>/)[1];
const elements=new Map();
function element(id){if(!elements.has(id))elements.set(id,{value:'',checked:false,disabled:false,textContent:'',listeners:{},addEventListener(name,fn){this.listeners[name]=fn;}});return elements.get(id);}
element('examples').value='cons';element('source').value='(CONS (QUOTE HELLO) (QUOTE WORLD))';
const blobs=new Map();let blobId=0;
class LocalWorker{
 constructor(url){const text=blobs.get(url);assert(text);this.actual=new Worker(`const {parentPort}=require('worker_threads');globalThis.self=globalThis;globalThis.postMessage=data=>parentPort.postMessage(data);new Function('module',${JSON.stringify(text)})(undefined);parentPort.on('message',data=>globalThis.onmessage({data}));`,{eval:true});this.actual.on('message',data=>this.onmessage?.({data}));this.actual.on('error',e=>this.onerror?.({message:e.message}));}
 postMessage(data){this.actual.postMessage(data);}terminate(){return this.actual.terminate();}
}
const context=vm.createContext({document:{getElementById:element},Worker:LocalWorker,Blob:class{constructor(parts){this.source=parts.join('');}},URL:{createObjectURL(b){const key='blob:'+ ++blobId;blobs.set(key,b.source);return key;},revokeObjectURL(url){blobs.delete(url);}},setTimeout,clearTimeout});
vm.runInContext(code,context);const tests=[];
function event(id,name='click',data={}){element(id).listeners[name](data);}
async function finished(){const start=Date.now();while(element('run').disabled){if(Date.now()-start>5000)throw Error('UI run timed out');await new Promise(r=>setTimeout(r,10));}}
(async()=>{
 assert.equal(vm.runInContext('outputText([249, 130])',context),'∙é');tests.push('CP437 output display');
 const expected={cons:'(HELLO . WORLD)',lambda:'A',cond:'YES',gc:'NIL',recursive:'(A (B C) D)',metacircular:'A',church:'((T T T T T) (T T T T T T))',reverse:'(D C B A)',differentiate:'(PLUS (TIMES 1 X) (TIMES X 1))',flatten:'(A B C D E)',lookup:'SECOND',map:'((A) (B) (C))',filter:'(A A)'};
 for(const key of ['cons','lambda','cond','read','gc','recursive','metacircular','church','reverse','differentiate','flatten','lookup','map','filter']){
  element('examples').value=key;event('examples','change');event('run');assert(element('run').disabled);assert(!element('stop').disabled);await finished();
  assert.equal(element('status').textContent,'Finished',key+': '+element('status').textContent);
  if(expected[key])assert.equal(element('result').textContent,expected[key]);
  if(key==='read')assert.equal(element('output').textContent,'(A B) (A B)');
  tests.push('example '+key);
 }
 element('source').value='(QUOTE A';event('run');await finished();assert.match(element('status').textContent,/closing parenthesis/);tests.push('syntax error rendered');
 element('source').value='NIL';event('run');event('stop');assert.equal(element('status').textContent,'Stopped');assert(!element('run').disabled);tests.push('Stop restores controls');
 event('reset');assert.equal(element('status').textContent,'Ready');assert.equal(element('result').textContent,'—');tests.push('Reset clears view and restores example');
 element('source').value='(QUOTE KEYBOARD)';let prevented=false;event('source','keydown',{ctrlKey:true,key:'Enter',preventDefault(){prevented=true;}});await finished();assert(prevented);assert.equal(element('result').textContent,'KEYBOARD');tests.push('keyboard shortcut');
 fs.writeFileSync(__dirname+'/evidence/ui-logic-test-report.json',JSON.stringify({engine:process.version,passed:tests.length,tests,browserRenderingVerified:false},null,2)+'\n');console.log('PASS',tests.length,'UI interaction tests; actual browser rendering not tested');
})().catch(e=>{console.error(e);process.exitCode=1;});
