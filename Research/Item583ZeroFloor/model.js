// Exhaustive abstract Floor/Covered control (NOT scanner reachability).
// One monotone stack entry per width 0..4, absent/map/sequence; sentinel omitted.
// ks is an arbitrary subset of widths up to park index; model checks only map widths.
let counts={valid_partial:0,full_cover:0,missing_lower:0,law_mismatches:0,popped_mapping_cases:0,covered_popped_mapping_cases:0,missing_popped_mapping_cases:0,missing_at_or_above_floor:0,zero_floor_missing_popped_mapping_cases:0};let sample=null;
for(let code=1;code<243;code++){
 let stack=[],x=code; for(let w=0;w<5;w++){let k=x%3;x=Math.floor(x/3);if(k)stack.push({width:w,kind:k===1?"map":"seq"})}
 const n=stack.at(-1).width;
 for(let mask=0;mask<(1<<(n+1));mask++){
  const ks=Array.from({length:n+1},(_,i)=>i).filter(i=>mask&(1<<i));
  for(let lo=0;lo<=n;lo++){
   if(ks.some(w=>w<lo))continue;
   let maps=stack.filter(e=>e.kind==="map");
   if(maps.some(e=>e.width>=lo&&!ks.includes(e.width)))continue;
   counts.valid_partial++;
   let full=maps.every(e=>ks.includes(e.width));let lower=maps.filter(e=>e.width<lo).every(e=>ks.includes(e.width));
   if(full)counts.full_cover++;else counts.missing_lower++;
   if(full!==lower)counts.law_mismatches++;
   for(let e of maps.filter(e=>e.width<n)){
    counts.popped_mapping_cases++;if(ks.includes(e.width))counts.covered_popped_mapping_cases++;else{
     counts.missing_popped_mapping_cases++;
     if(e.width>=lo)counts.missing_at_or_above_floor++;
     if(lo===0)counts.zero_floor_missing_popped_mapping_cases++;
     if(!sample)sample={stack,ks,lo,n,landing:e.width};
    }
   }
  }
 }
}
console.log(JSON.stringify({counts,sample,scope:"Exhaustive monotone abstract stacks on widths 0..4; not scanner reachability or Lean qualification."},null,2));
if(counts.law_mismatches||counts.missing_at_or_above_floor||counts.zero_floor_missing_popped_mapping_cases||!counts.missing_popped_mapping_cases)process.exit(1);
