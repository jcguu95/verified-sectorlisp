/* Runtime host and WASM_BYTES are embedded by package.py. */
const wasmModule = new WebAssembly.Module(WASM_BYTES);
self.onmessage = ({data}) => {
 let runtime, result = null, error = null, rendered = null;
 try {
  runtime = new SectorLispAPI.SectorLisp(wasmModule, {fuel: data.fuel ?? 1000000, heap_limit: data.heap_limit ?? 65536, atom_limit: data.atom_limit ?? 32768});
  const root = runtime.parse(data.source, !!data.program);
  result = runtime.evaluate(root, data.input || '');
 } catch (e) {error = e.message || String(e);}
 if (runtime && result !== null) try {rendered = runtime.render(result, true);} catch (e) {rendered = '#<raw '+result+'> ('+e.message+')';}
 self.postMessage({id:data.id,result,rendered,error,output:runtime?.output || [],events:runtime?.events || [],
  steps:runtime?.exports.steps.value || 0,cells:runtime?.exports.heap_count.value || 0,
  dynamicHits:runtime?.exports.dynamic_hits.value || 0,remainingInput:runtime?.keys.slice(runtime.position) || [],
  parseSteps:runtime?.parseSteps || 0});
};
