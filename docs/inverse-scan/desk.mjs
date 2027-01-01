// SPDX-License-Identifier: 0BSD
import {calculate,presets} from './model.mjs';
const $=id=>document.getElementById(id);
let receipt=null;
const fields=['q','c','signal','noise','outside','margin','bound'];
function clear(message='Inputs changed. Check again.'){
 receipt=null;$('export').disabled=true;$('verdict').textContent='Not checked';$('message').textContent=message;
 for(const f of fields)$(f).textContent='—';
 $('witnesses').textContent='';$('probe').textContent='';$('error').textContent='';
}
function run(){
 clear('');
 try{
  const raw=$('input').value;if(raw.length>64000)throw Error('Model text exceeds 64 KB.');
  const input=JSON.parse(raw);if(!input||typeof input!=='object'||Array.isArray(input))throw Error('Expected a JSON object.');
  input.classification=$('classification').value;
  receipt=calculate(input);
  const r=receipt;
  const [title,description]={
   'conditional-lower-bound':['Conditional lower bound','Every compatible model has at least '+r.lowerBound+' total deficit in this region. The certificate alone does not establish that a compatible model exists.'],
   'no-admissible-model':['No admissible model','This exact certificate contradicts the assumed measurements, caps and error bounds.'],
   inconclusive:['Inconclusive','This certificate does not establish a positive regional deficit or inconsistency.']
  }[r.result];
  $('verdict').textContent=title;$('message').textContent=description;
  for(const f of fields)$(f).textContent=f==='bound'?(r.lowerBound??'—'):Array.isArray(r[f])?r[f].join(', '):r[f];
  $('witnesses').textContent=r.witnesses.length?'':'No candidate vectors supplied.';
  for(const [i,w] of r.witnesses.entries()){const p=document.createElement('p');p.textContent='Candidate '+(i+1)+': '+(w.compatible?'Compatible':'Not compatible')+'; region total '+w.regionTotal+'; residual ['+w.residual.join(', ')+']; '+(w.inBox?'within box':'outside box')+'.';$('witnesses').append(p)}
  $('probe').textContent=r.probe?'Predicted readings '+r.probe.predictions.join(' vs ')+'; gap '+r.probe.gap+' vs 2ε = '+r.probe.threshold+'. '+(r.probe.separates?'Separates these two compatible candidates.':'Does not certify separation between two compatible candidates.'):'No added probe supplied.';
  $('export').disabled=false;
 }catch(error){$('error').textContent=error.message;$('verdict').textContent='Invalid input';}
}
function choose(key){const {classification,...rest}=presets[key];$('classification').value=classification;$('input').value=JSON.stringify(rest,null,2);run()}
for(const key of Object.keys(presets))$(key).addEventListener('click',()=>choose(key));
$('input').addEventListener('input',()=>clear());$('classification').addEventListener('change',()=>clear());$('check').addEventListener('click',run);
$('export').addEventListener('click',()=>{if(!receipt)return;const url=URL.createObjectURL(new Blob([JSON.stringify(receipt,null,2)+'\n'],{type:'application/json'}));const a=document.createElement('a');a.href=url;a.download='wavelib-inverse-scan-receipt.json';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000)});
for(const button of document.querySelectorAll('[data-case]'))button.addEventListener('click',()=>{choose(button.dataset.case);$('input').scrollIntoView({block:'start'})});
choose(location.hash==='#giza'?'sharp':'ambiguity');
