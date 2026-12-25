const WASM_BYTES=Uint8Array.from(atob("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BmRldGFpbAcDAANlbmQBBXBhZ2VzAgVncm93bggBAAFwCQIAAXABBWluZGV4CgIAAXABAWELAgABcAEBYQwEAAFwAQFxAgVpbmRleAMBYQ0GAARuYW1lAQNlbnYCB2JpbmRpbmcDBHRhaWwEA2tleQUFdmFsdWUOCAAKcGFyYW1ldGVycwEGdmFsdWVzAgNlbnYDBG5hbWUEBXJlc3RwBQV2YWx1ZQYFcmVzdHYHB2JpbmRpbmcPCAAEbWFyawEEYmFzZQIBcAMFaW5kZXgEAWEFBGhlYWQGBHRhaWwHA25ldxAIAARtYXJrAQFwAgRiYXNlAwRyb290BAVjb3VudAUBaQYEZnJvbQcCdG8RBgAEYXJncwEDZW52AgpleHByZXNzaW9uAwpzYXZlZF90YWlsBARoZWFkBQR0YWlsEgYAB2NsYXVzZXMBA2VudgIGY2xhdXNlAwR0ZXN0BAlwcmVkaWNhdGUFBHRhaWwTCgACZm4BBGFyZ3MCA2VudgMHZm5fdGFpbAQKcGFyYW1ldGVycwUIZXh0ZW5kZWQGAXAHBHRhaWwIAXEJCXJlZ2lzdGVycxQGAAJmbgEEYXJncwIDZW52AwRtYXJrBAZ2YWx1ZXMFBnJlc3VsdBUEAAFwAQNlbnYCAmZuAwRhcmdzFgMAAXABA2VudgIFaW5kZXgXAQAEYnl0ZRgBAARieXRlGQEAA2tleRoDAAZsZW5ndGgBA29sZAIDa2V5GwMABm9mZnNldAEGbGVuZ3RoAgFpHAQABmxlbmd0aAEBaQIGb2Zmc2V0AwNlbmQdAQAGbGVuZ3RoHgMABmxlbmd0aAEEaGVhZAIEdGFpbCACAAlyZWdpc3RlcnMBBGJ5dGUhAwAGb2Zmc2V0AQlyZWdpc3RlcnMCBGJ5dGUiAgABcAEJcmVnaXN0ZXJzIwYAAXABBm1hcmtlcgIJcmVnaXN0ZXJzAwRoZWFkBApzYXZlZF90YWlsBQZtaWRkbGUDcgMQAgAEZG9uZQEEbW92ZRsCAgRkb25lAwdjb21wYXJlHAgADWJ1aWx0aW5zX2RvbmUBCGJ1aWx0aW5zAwpuYW1lc19kb25lBAVuYW1lcwYDbnVsBwdhZHZhbmNlCAljb3B5X2RvbmUJCWNvcHlfbmFtZQQMAQAJbm9kZV90eXBlB30MAA1pbml0aWFsX2NvdW50AQpoZWFwX2NvdW50AgZmaW5pc2gDBGZ1ZWwEBXN0ZXBzBQpoZWFwX2xpbWl0BgphdG9tX2xpbWl0BwVjYWNoZQgHcGVuZGluZwkHc2NyYXRjaAoLc3RhdGljX2hpdHMLDGR5bmFtaWNfaGl0cw=="),c=>c.charCodeAt(0));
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

/* Runtime host and WASM_BYTES are embedded by package.py. */
const wasmModule = new WebAssembly.Module(WASM_BYTES);
self.onmessage = ({data}) => {
 let runtime, result = null, error = null, rendered = null;
 try {
  runtime = new SectorLispAPI.SectorLisp(wasmModule, {fuel: data.fuel ?? 1000000, heap_limit: data.heap_limit ?? 65536, atom_limit: data.atom_limit ?? 32768});
  const root = runtime.parse(data.source, true);
  result = runtime.evaluate(root, data.input || '');
 } catch (e) {error = e.message || String(e);}
 if (runtime && result !== null) try {rendered = runtime.render(result, true);} catch (e) {rendered = '#<raw '+result+'> ('+e.message+')';}
 self.postMessage({id:data.id,result,rendered,error,output:runtime?.output || [],events:runtime?.events || [],
  steps:runtime?.exports.steps.value || 0,cells:runtime?.exports.heap_count.value || 0,
  dynamicHits:runtime?.exports.dynamic_hits.value || 0,remainingInput:runtime?.keys.slice(runtime.position) || [],
  parseSteps:runtime?.parseSteps || 0});
};
