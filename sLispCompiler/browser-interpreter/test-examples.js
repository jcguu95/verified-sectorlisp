'use strict';
const fs=require('fs'),assert=require('assert'),{SectorLisp}=require('./interpreter.js');
const module_=new WebAssembly.Module(fs.readFileSync(__dirname+'/interpreter.wasm'));
const source=name=>fs.readFileSync(__dirname+'/examples/'+name+'.lisp','utf8');
const cases=[];
function check(name,text,expected){const runtime=new SectorLisp(module_,{heap_limit:65536});const root=runtime.parse(text,true);const result=runtime.evaluate(root,'');const actual=runtime.render(result,true);assert.equal(actual,expected,name);cases.push({name,expected,steps:runtime.exports.steps.value});}
check('metacircular first atom',source('metacircular'),'A');
check('Church arithmetic showcase',source('church'),'((T T T T T) (T T T T T T))');
check('reverse',source('reverse'),'(D C B A)');
check('symbolic product rule',source('differentiate'),'(PLUS (TIMES 1 X) (TIMES X 1))');
for(const [name,expected] of [['flatten','(A B C D E)'],['lookup','SECOND'],['map','((A) (B) (C))'],['filter','(A A)']])check(name,source(name),expected);
const churchPrefix=source('church').split('\n (CONS (ADD')[0],numerals=['ZERO','ONE','TWO','THREE'];
const marks=n=>n?'('+Array(n).fill('T').join(' ')+')':'NIL';
for(let n=0;n<4;n++){
 check('Church '+n,churchPrefix+'\n ('+numerals[n]+' MARK NIL))',marks(n));
 check('successor '+n,churchPrefix+'\n (SUCC '+numerals[n]+' MARK NIL))',marks(n+1));
 for(let m=0;m<4;m++)for(const [op,answer] of [['ADD',n+m],['MUL',n*m]])check(op+' '+n+' '+m,churchPrefix+'\n ('+op+' '+numerals[n]+' '+numerals[m]+' MARK NIL))',marks(answer));
}
const metaPrefix=source('metacircular').split('\n (EVALUATE\n')[0];
for(const [expression,expected] of [['NIL','NIL'],['(QUOTE HELLO)','HELLO'],['(CONS (QUOTE A) NIL)','(A)'],['(EQ (QUOTE A) (QUOTE A))','T'],['(ATOM (QUOTE (A)))','NIL'],['(COND (NIL (QUOTE NO)) ((QUOTE T) (QUOTE YES)))','YES']])check('metacircular '+expression,metaPrefix+'\n (EVALUATE (QUOTE '+expression+') NIL))',expected);
fs.writeFileSync(__dirname+'/evidence/examples-test-report.json',JSON.stringify({engine:process.version,passed:cases.length,cases},null,2)+'\n');console.log('PASS',cases.length,'example / Church arithmetic / metacircular tests');
