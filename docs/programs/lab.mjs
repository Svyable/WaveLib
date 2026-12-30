// SPDX-License-Identifier: 0BSD
import {design, sparse, haar, decision, feedback} from "./model.mjs";

const byId = id => document.getElementById(id);
const value = id => Number(byId(id).value);
const str = x => String(+x.toFixed(3));
const mint = "#7af0cf", violet = "#b9a4ff", muted = "#344858", orange = "#ffbf89";
const text = (x,y,label,color="#c7d4e2",anchor="start") =>
  '<text x="'+x+'" y="'+y+'" fill="'+color+'" text-anchor="'+anchor+'">'+label+'</text>';
const rect = (x,y,w,h,color) => '<rect rx="3" x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" fill="'+color+'"/>';
const range = (id,name,min,max,v,step=1) =>
  '<label>'+name+'<output id="'+id+'Value" for="'+id+'"></output><input type="range" id="'+id+
  '" min="'+min+'" max="'+max+'" step="'+step+'" value="'+v+'"></label>';
const choose = (id,name,items) => '<label>'+name+'<select id="'+id+'">'+
  items.map((t,i) => '<option value="'+i+'">'+t+'</option>').join("")+'</select></label>';

function display(labels, svg, stats, explanation) {
  byId("legend").innerHTML = labels.map((l,i) => '<span class="'+["a","b","warn"][i]+'">'+l+'</span>').join("");
  byId("graph").innerHTML = '<svg viewBox="0 0 600 265" role="img" aria-label="'+labels.join(" and ")+'">'+svg+'</svg>';
  byId("stats").innerHTML = stats.map(([label,v],i) =>
    '<div><span>'+label+'</span><strong class="'+["a","b",""][i]+'">'+v+'</strong></div>').join("");
  byId("explain").textContent = explanation;
}

// Paired bars share a single symmetric vertical scale.
function bars(x,y,rails=false) {
  const max = Math.max(1,...x.map(Math.abs),...y.map(Math.abs));
  const w = 536 / x.length;
  let s = "";
  for (const a of [max,0,-max]) {
    const top = 125 - 100*a/max;
    s += text(59,top+6,str(a),"#9db0c1","end") + rect(60,top,536,1,muted);
  }
  [x,y].forEach((series,j) => series.forEach((a,i) => {
    const h = a*100/max;
    s += rect(60+(i+.08+.44*j)*w,125-Math.max(h,0),w*.39,Math.abs(h),j ? violet : mint);
  }));
  if (rails) for (const r of [-1,1]) s += rect(60,125+100*r/max,536,2,orange);
  return s + text(60,255,"0") + text(596,255,"sample "+(x.length-1),undefined,"end");
}

const demos = {
  design: {
    question:"When does choosing the next test matter?",
    description:"Find a hidden integer using one-bit answers. Compare questions chosen along one path with a fixed list that must work for every possible state.",
    source:"WaveLib/Seed/BinaryDesign.lean", result:"Sharp bound for noiseless binary tests",
    claim:"A tree of depth k uses at most 2ᵏ − 1 distinct queries. Ordered comparisons attain this bound. For binary codes closed under XOR and containing zero, coordinate reads have no adaptive advantage.",
    controls:choose("family","Available tests",["Ordered thresholds","Binary coordinates"])+
      range("depth","Bits of resolution",1,10,5)+range("hidden","Hidden integer",0,31,21),
    draw() {
      const k=value("depth"), cube=!!value("family");
      byId("proof").href = "https://github.com/Svyable/WaveLib/blob/main/WaveLib/Seed/" +
        (cube ? "ConflictAnchors.lean" : "BinaryDesign.lean");
      byId("hidden").max = 2**k-1;
      const x=value("hidden"), {n,path,fixed,found}=design(k,x,cube);
      const gap=Math.min(47,222/k), scale=345/n;
      let svg=text(115,22,"0")+text(460,22,n-1,undefined,"end");
      path.forEach(({lo,hi,mid,question,answer},i) => {
        const y=34+i*gap;
        svg += text(4,y+16,question)+rect(115,y,345,18,"#233646")+
          rect(115+lo*scale,y,Math.max(2,(hi-lo)*scale),18,"#63568c")+
          rect(115+(answer?mid:lo)*scale,y,Math.max(2,(hi-mid)*scale),18,mint)+
          text(481,y+16,(answer?"1 → ":"0 → ")+(hi-mid),mint);
      });
      svg += rect(114+(x+0.5)*scale,28,2,k*gap+1,orange);
      display(["Retained states","Eliminated half","Hidden value"],svg,
        [["Adaptive reads",k],["Fixed reads",fixed],["States",n]],
        "Recovered "+found+". "+(cube ?
          "Reading the bits in order identifies one of "+n+" possible words. Every bit is indispensable even with adaptive choices in the worst case.":
          "Omitting the test x > q for any q from 0 to "+(n-2)+" makes q and q + 1 indistinguishable. Bisection only visits "+k+" of those thresholds."));
    }
  },
  sparse: {
    question:"Which measurement finally distinguishes two signals?",
    description:"Each reading adds one power moment, starting with the sum of samples. These two sparse signals are chosen to agree until the last required reading.",
    source:"WaveLib/Seed/SparseRecovery.lean", result:"Sharp linear measurement count",
    claim:"For arbitrary real signals with at most s nonzero samples, some real linear sensor admits exact recovery iff it has at least min(N, 2s) readings. Power moments attain the minimum. The decoder may be nonlinear.",
    controls:range("size","Signal length N",1,12,8)+range("support","Sparsity s",0,8,3),
    draw() {
      const n=value("size");
      byId("support").max=n;
      const {x,y,m,gaps}=sparse(n,value("support"));
      display(["Signal A","Signal B"],bars(x,y),
        [["Minimum reads",m],["Equal moments",Math.max(0,m-1)],["Last gap",m?Math.abs(gaps.at(-1)):"—"]],
        m ? "The first "+(m-1)+" readings match. At power "+(m-1)+" the absolute difference jumps to "+Math.abs(gaps.at(-1))+". The theorem also rules out every other linear sensor with fewer readings." :
        "Zero sparsity leaves only the zero signal. No measurements are required.");
    }
  },
  haar: {
    question:"What does dropping small details cost?",
    description:"Split each block into a mean and a half-difference. Drop all details at or below the threshold, then reconstruct. The second example places a tie at every scale.",
    source:"WaveLib/Seed/Haar.lean", result:"Perfect reconstruction and sharp threshold loss",
    claim:"For depth d and threshold τ ≥ 0, the largest mean squared error is dτ² at every prescribed mean. Hard thresholding minimizes MSE plus τ² times the average number of retained details on a path.",
    controls:choose("block","Input block",["Step and impulse","Ties at every scale"])+
      range("scales","Depth",1,5,4)+range("tau","Threshold τ",0,4,1,.25),
    draw() {
      const {x,y,mse,bound,kept}=haar(value("scales"),value("tau"),!!value("block"));
      display(["Original","Reconstructed"],bars(x,y),
        [["Mean squared error",str(mse)],["Sharp bound",str(bound)],["Details kept",kept+" / "+(x.length-1)]],
        "The mean is unchanged. "+(!mse?"Every sample is recovered.":mse===bound?
          "The discarded energy reaches the worst-case bound.":"The discarded energy equals the reconstruction error."));
    }
  },
  decision: {
    question:"Does a smaller report keep every decision?",
    description:"Four equally weighted states produce a report. Remove boundaries to merge neighboring reports. A decision maker sees only the report and earns one point per correctly predicted target.",
    source:"integration/DecisionBridge.lean", result:"Deterministic Blackwell comparison",
    claim:"Perfect target prediction is equivalent to refinement. In the finite model this is also equivalent to MathEconLib garbling in the direction from report to target. Every target-based decision rule can then be implemented from the report.",
    controls:choose("task","Target to predict",["Low or high","Parity","Exact state"])+
      '<fieldset><legend>Keep a boundary between</legend>'+[0,1,2].map(i =>
        '<label><input id="cut'+i+'" type="checkbox" '+(i===1?"checked":"")+'>'+i+' and '+(i+1)+'</label>').join("")+'</fieldset>',
    draw() {
      const {target,report,guess,score,conflict}=decision([0,1,2].map(i => byId("cut"+i).checked),value("task"));
      let svg="";
      [[0,1,2,3],report,target,guess].forEach((row,j) => {
        const y=12+j*62;
        svg+=text(4,y+30,["State","Report","Target","Prediction"][j]);
        row.forEach((a,i) => {
          const x=150+i*112, error=j===3 && a!==target[i];
          svg+=rect(x,y,103,46,j===1?["#21524e","#433a68","#534338","#264962"][a]:"#223343")+
            text(x+52,y+30,j===1?"R"+a:a,error?orange:j===2?violet:mint,"middle");
        });
      });
      display(["Prediction","Target","Miss"],svg,
        [["Correct",score+" / 4"],["Reports",new Set(report).size],["Lossless",score===4?"Yes":"No"]],
        score===4?"Equal reports always imply equal targets. Try changing the task without changing the report.":
        "States "+conflict.join(" and ")+" share a report and have different targets. No decision rule on these reports can score four points.");
    }
  },
  compiler: {
    question:"What bound survives compilation?",
    description:"The graph emits g times the old register, then updates z to a·z + x. Try the strongest certified gain or exceed it. The input magnitude is ½ and the register starts at zero.",
    source:"WaveLib/Seed/GraphCompiler.lean", result:"From recurrence to stack instructions",
    claim:"Compiled rational graphs agree with their source on every block and final register. For this one-pole graph, |a| < 1, g ≥ 0 and g/2 ≤ 1 − |a| imply every exact output sample lies in [−1, 1].",
    controls:range("pole","Feedback a",-.875,.875,-.75,.125)+range("gain","Gain g",0,3,.5,.125)+
      '<button id="ceiling" type="button">Set certified gain</button>',
    draw() {
      const {x,y,safe,limit,peak}=feedback(value("pole"),value("gain"));
      display(["Input","Output","±1 rails"],bars(x,y,true),
        [["Peak in trace",str(peak)],["Gain ceiling",limit],["Bound applies",safe?"Yes":"No"]],
        (safe?"The bound applies at every sample.":peak>1?"This trace crosses a rail.":"The sufficient bound fails. This short trace stays inside the rails.")+
        " The browser illustrates the recurrence. CI runs the Lean stack interpreter against independent exact arithmetic.");
    }
  }
};

function loadDemo() {
  const fragment = location.hash.slice(1);
  const name = Object.hasOwn(demos,fragment) ? fragment : "design";
  const demo = demos[name];
  for (const link of document.querySelectorAll("nav a")) {
    if (link.hash === "#"+name) link.setAttribute("aria-current","page");
    else link.removeAttribute("aria-current");
  }
  for (const key of ["question","description","result","claim"]) byId(key).textContent=demo[key];
  byId("proof").href="https://github.com/Svyable/WaveLib/blob/main/"+demo.source;
  byId("controls").innerHTML=demo.controls;
  function draw() {
    demo.draw();
    for (const el of document.querySelectorAll("input[type=range]")) byId(el.id+"Value").value=el.value;
  }
  byId("controls").oninput=draw;
  if (name==="compiler") byId("ceiling").onclick=()=>{
    byId("gain").value=feedback(value("pole"),0).limit;
    draw();
  };
  draw();
}
window.addEventListener("hashchange",loadDemo);
loadDemo();
