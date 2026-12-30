const fs=require("node:fs")
const code=fs.readFileSync("docs/nmr/index.html","utf8").split("<script>")[1].split("</script>")[0]
const nodes={};for(const m of fs.readFileSync("docs/nmr/index.html","utf8").matchAll(/id="(\w+)"[^>]*?value="([^"]*)"/g))nodes[m[1]]={value:m[2]}
const document={getElementById:id=>nodes[id]??={}}
const {train,ideal,inverse}=new Function("document",code+";return {train,ideal,inverse}")(document)
function check(b){if(!b)throw Error("NMR regression")}
check(nodes.flag.textContent.includes("Echo within")&&nodes.result.textContent.includes("mm²"))
nodes.off.onclick();check(nodes.flag.textContent.includes('Residual'))
nodes.reset.onclick();check(nodes.flag.textContent.includes('Echo within'))
let count=0
for(let T=1;T<=20;T++)for(let n=1;n<=6;n++){
 let a=train(T,ideal(T,n));check(a.balanced&&Math.abs(a.B-a.best)<1e-9)
 function visit(p,t,q,s){
  if(p.length===n){
   if(q+s*(T-t)!==0)return
   let b=train(T,p),integral=0
   for(let i=1;i<b.points.length;i++){
    let [x,y]=b.points[i-1],[u,v]=b.points[i]
    integral+=(u-x)*(y*y+y*v+v*v)/3
   }
   check(b.balanced&&Math.abs(b.B-integral)<1e-9&&Math.abs(b.B-b.best-b.E)<1e-9&&b.E+1e-9>=b.lower)
   check((b.E<1e-10)===p.every((x,i)=>2*n*x===T*(2*i+1)));count++;return
  }
  for(let x=t;x<=T;x++)visit([...p,x],x,q+s*(x-t),-s)
 }
 visit([],0,0,1)
}
for(let sign of [-1,1]){let D=.001,g=12000,T=.08,e=.01
 let amplitude=(n,z)=>Math.exp(-.5-D*g*g*T**3/(12*n*n)+z)
 let a=inverse(T,4,8,g,amplitude(4,-sign*e),amplitude(8,sign*e),e)
 check(Math.abs(a.D-D-sign*a.r)<1e-14)}
console.log(count+" balanced schedules, UI presets and both error witnesses passed")