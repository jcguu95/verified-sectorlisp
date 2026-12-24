/* Sector Lisp host: parsing, evaluation, allocation, GC and PRINT execute in WASM. */
(function (scope) {
'use strict';
const errors = ['unreachable runtime error','evaluation fuel exhausted','heap capacity exhausted',
'atom storage exhausted','invalid heap pointer','atomic field outside supplied data',
'unrepresentable raw word','EOF during READ','READ accepts ASCII input','empty reader token',
'unbound variable','invalid association list','invalid binding','invalid parameter list',
'insufficient argument list','no COND clause selected','invalid GC source pointer',
'unterminated atom name','Wasm linear memory capacity exhausted'];
function sourceText(text, program = false) {
 if (text.length > 65536) throw Error('Source exceeds 65536 characters');
 if (/[^\x09-\x0d\x20-\x7f]/.test(text)) throw Error('Source accepts ASCII input');
 const tokens = text.match(/[()]|[^\s()]+/g) || []; let pos = 0;
 function parse(depth) {
  if (depth > 256) throw Error('Source nesting exceeds 256');
  const token = tokens[pos++];
  if (token === undefined) throw Error('Missing expression or closing parenthesis');
  if (token === ')') throw Error('Unexpected closing parenthesis');
  if (token !== '(') return token;
  const list = [];
  while (tokens[pos] !== ')') list.push(parse(depth + 1));
  pos++; return list;
 }
 let form = parse(0);
 if (pos !== tokens.length) throw Error('Expected one source expression');
 if (program && Array.isArray(form) && form[0] === 'PROGRAM') {
  if (form.length !== 3 || !Array.isArray(form[1])) throw Error('Invalid PROGRAM');
  const defs = form[1];
  for (const d of defs) if (!Array.isArray(d) || d.length !== 3 || typeof d[0] !== 'string' || !Array.isArray(d[1])) throw Error('Invalid PROGRAM definition');
  form = [['LAMBDA', defs.map(d => d[0]), form[2]], ...defs.map(d => ['QUOTE', ['LAMBDA', d[1], d[2]]])];
 }
 function format(f) {return Array.isArray(f) ? '(' + f.map(format).join(' ') + ')' : f;}
 return format(form) + ' ';
}
class SectorLisp {
 constructor(module, options = {}) {
  this.options = options; this.events = []; this.output = []; this.rules = []; this.keys = []; this.position = 0; this.phase = 'idle';
  const imports = {sectorlisp: {
   read_key: () => this.position < this.keys.length ? this.keys[this.position++] : -1,
   write_byte: byte => {this.output.push(byte); if (this.output.length > 262144) throw Error('Output limit exceeded');},
   event: (kind,a,b,c) => {
    if (this.options.mutations) for (const m of this.options.mutations) if (m.event === this.events.length) {
     if (m.cell >= this.exports.heap_count.value) throw Error('Mutation outside current heap');
     new DataView(this.exports.memory.buffer).setUint32(65536+8*m.cell+(m.cdr?4:0),m.value,true);
    }
    this.events.push(kind === 0 ? ['keyboard',a,b] : ['teletype',a,b,c]);
    if (this.events.length > 524288) throw Error('Event limit exceeded');
   },
   hit: index => {if (!this.rules.includes(index)) this.rules.unshift(index);},
   abort: (code,detail) => {throw Error((errors[code] || 'Runtime error') + ([4,5,6].includes(code) ? ' '+detail : ''));}
  }};
  this.instance = new WebAssembly.Instance(module, imports); this.exports = this.instance.exports;
  for (const key of ['fuel','heap_limit','atom_limit']) if (options[key] !== undefined) {
   const value = options[key];
   if (!Number.isInteger(value) || value < 0 || value > ({fuel:10000000,heap_limit:1000000,atom_limit:32768})[key]) throw Error('Invalid '+key);
   this.exports[key].value = value;
  }
  // Existing run initializes the scratch buffer; its NIL tick is excluded.
  const fuel = this.exports.fuel.value; this.exports.fuel.value = 1;
  this.exports.run(); this.exports.fuel.value = fuel; this.exports.steps.value = 0; this.rules = [];
 }
 input(keys) {this.keys = Array.from(keys); this.position = 0;}
 clearEffects() {this.events=[];this.output=[];this.rules=[];}
 seed(metadata) {
  const required = 65536+8*metadata.initial_heap.length;
  if (required > this.exports.memory.buffer.byteLength) this.exports.memory.grow(Math.ceil((required-this.exports.memory.buffer.byteLength)/65536));
  new Uint8Array(this.exports.memory.buffer).set(metadata.atoms,0);
  const view=new DataView(this.exports.memory.buffer);
  metadata.initial_heap.forEach((cell,i) => {view.setUint32(65536+8*i,cell[0],true);view.setUint32(65540+8*i,cell[1],true);});
  this.exports.heap_count.value=metadata.initial_count;this.exports.finish.value=metadata.finish;
  this.input(metadata.input); this.options.mutations=metadata.mutations; this.phase='evaluation';
 }
 parse(text, program = false) {
  const prepared=sourceText(text,program);this.phase='source';this.input(Array.from(prepared,c=>c.charCodeAt(0)));
  const root=this.exports.read()>>>0;
  this.sourceEvents=this.events;this.sourceOutput=this.output;this.parseSteps=this.exports.steps.value;
  // Source input is a separate stream from runtime READ, with a fresh cache.
  this.exports.cache.value=0;this.exports.pending.value=0;this.clearEffects();return root;
 }
 evaluate(root,input = null) {
  if(input!==null) {
   if(input.length>65536 || /[^\x00-\x7f]/.test(input)) throw Error('READ accepts at most 65536 ASCII characters');
   this.input(Array.from(input,c=>c.charCodeAt(0)));
  }
  this.phase='evaluation';return this.exports.evaluate(root,0)>>>0;
 }
 render(pointer, pretty = false) {
  const view=new DataView(this.exports.memory.buffer), bytes=new Uint8Array(this.exports.memory.buffer);
  let budget=16384;
  const atom=p=>{if(p===0)return 'NIL';let end=p;while(end<32768 && bytes[end])end++;if(end===32768)throw Error('Unterminated result name');return String.fromCharCode(...bytes.subarray(p,end)) || '#<raw '+p+'>';};
  const cell=p=>{if(p%4 || p<32768 || (p-32768)/4>=this.exports.heap_count.value)throw Error('Invalid result pointer');const a=65536+2*(p-32768);return [view.getUint32(a,true),view.getUint32(a+4,true)];};
  function visit(p,depth) {
   if(--budget<0 || depth>256)throw Error('Result is too large to display');
   if(p<32768)return atom(p);
   const [head,tail]=cell(p);
   if(!pretty)return '('+visit(head,depth+1)+' . '+visit(tail,depth+1)+')';
   const parts=[visit(head,depth+1)];let t=tail;
   while(t>=32768){if(--budget<0)throw Error('Result is too large to display');const [h,q]=cell(t);parts.push(visit(h,depth+1));t=q;}
   return '('+parts.join(' ')+(t===0?'':' . '+visit(t,depth+1))+')';
  }
  return visit(pointer,0);
 }
 snapshot(result,status='exit',wantRender=false,ruleNames=null) {
  const count=this.exports.heap_count.value,view=new DataView(this.exports.memory.buffer),heap=[];
  for(let i=0;i<count;i++)for(const p of [view.getUint32(65536+8*i,true),view.getUint32(65540+8*i,true)])heap.push(p&255,(p>>>8)&255);
  return {status,ax:result,cx:32768+4*count,bp:this.exports.cache.value,heap,
   data:Array.from(new Uint8Array(this.exports.memory.buffer,0,4096)),events:this.events,keys:this.keys.slice(this.position),output:this.output,
   steps:this.exports.steps.value,finish:this.exports.finish.value,rules:this.rules.map(i=>ruleNames?ruleNames[i]:i),
   render:wantRender&&result!==null?this.render(result):null,static_hits:this.exports.static_hits.value,dynamic_hits:this.exports.dynamic_hits.value};
 }
}
const api={SectorLisp,sourceText,errors};if(typeof module!=='undefined'&&module.exports)module.exports=api;else scope.SectorLispAPI=api;
})(typeof self!=='undefined'?self:globalThis);
