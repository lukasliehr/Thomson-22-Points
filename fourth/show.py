"""Generate the optional offline diagram from the verified order and edge intersection."""
from atlas import *
import math,json
R,_=read('shared',source());C=set.intersection(*R.values())
F=boundaries(C,orientation(R[REF]));out=F[-2]
P=[[0,0] for _ in V];H=adj(C)
for j,i in enumerate(out):P[i]=(350+320*math.cos(j*math.pi/3),305+320*math.sin(j*math.pi/3))
for _ in range(250):
    for i in V:
        if i not in out:P[i]=tuple(sum(P[j][c] for j in H[i])/len(H[i]) for c in range(2))
P=[list(map(round,p)) for p in P]
def det(a,b,c):
    (x,y),(r,s),(t,u)=P[a],P[b],P[c]
    return (r-x)*(u-y)-(t-x)*(s-y)
assert min(math.dist(P[i],P[j]) for i,j in PAIRS)>34
for f in F:
    assert all(det(a,b,c)>0 for a,b,c in choose(f,3)) or all(det(a,b,c)<0 for a,b,c in choose(f,3))
for a,b in C:
    for c in V:
        if c in (a,b):continue
        X,Y,Z=P[a],P[b],P[c]
        if all(sum((u-v)*(w-v) for u,v,w in zip(U,W,Z))>0 for U,W in [(X,Y),(Y,X)]):assert abs(det(a,b,c))/math.dist(X,Y)>15
stages={(4,5):0}
for i,(v,a,b) in enumerate(STEPS,1):
    for j in (a,b):stages[edge(v,j)]=i
def poly(f):return ' '.join(f'{P[i][0]},{P[i][1]}' for i in f)
def svg():
 yield '<svg viewBox="0 0 700 610" role="img" aria-label="Common plane graph on 22 numbered vertices" xmlns="http://www.w3.org/2000/svg"><g>'
 for f in F:
    if f!=out and len(f)>3:yield f'<polygon fill="#eef1f4" points="{poly(f)}"/>'
 yield '<polygon id="focus" points="" fill="#ffdf91"/>'
 for a,b in sorted(C):
    k=stages.get((a,b),21)
    yield f'<polyline data-k="{k}" points="{poly([a,b])}" class="edge {"known" if k<=20 else "derived"}"/>'
 for v,(x,y) in enumerate(P):yield f'<g id="v{v}" transform="translate({x} {y})"><circle r="13"/><text y="4.3">{v}</text></g>'
 yield '</g></svg>'
page="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Reconstructing 22 points</title>
<style>
*{box-sizing:border-box}body{margin:0 auto;padding:32px 4vw;max-width:1220px;color:#172e3c;background:#f6f7f7;font:16px/1.53 system-ui,sans-serif}
header{color:#006754;letter-spacing:.14em;font-size:12px;font-weight:700}h1{font:normal clamp(30px,4vw,47px)/1.1 Georgia,serif;letter-spacing:-.03em;margin:10px 0}
main{display:grid;grid-template-columns:1.75fr 1fr;gap:26px;margin:26px auto}figure,article{margin:0;border:1px solid #dfe4e6;background:white;padding:18px;border-radius:12px}
article{padding:24px}svg{width:100%;display:block}.edge{fill:none;stroke-width:3}.known{stroke:#007b72}.derived{stroke:#7d8b98;stroke-dasharray:6 5;stroke-width:2}.inactive{stroke:#dbe2e4;stroke-width:2}.current{stroke:#c25205;stroke-width:4}
circle{fill:white;stroke:#25435a;stroke-width:1.65}text{fill:#162d40;font:600 12px system-ui;text-anchor:middle}.new circle{fill:#ffe4a8;stroke:#c25205;stroke-width:2}.base circle{fill:#d7f0eb;stroke:#007b72;stroke-width:2}
figcaption{display:flex;flex-wrap:wrap;justify-content:center;gap:14px;font-size:13px;margin:12px 0}figcaption span:before{content:'';display:inline-block;width:25px;border-top:3px solid #007b72;margin:0 6px 4px 0}
figcaption span+span:before{border-top:2px dashed #7d8b98}label{color:#006754;font-weight:650}h2{font:normal 28px Georgia;margin:12px 0}.bar{display:flex;gap:8px;align-items:center;margin:15px 0}input{width:100%;accent-color:#007b72}
button{color:#163d4b;border:1px solid #b6c8c9;background:#fff;border-radius:6px;padding:8px 11px;font-size:14px;cursor:pointer}button:disabled{opacity:.35}button:hover{background:#e8f4f3}#result{min-height:145px;margin-top:24px;padding-top:18px;border-top:1px solid #dce5e7}small{display:block;color:#546576}#stats{font-weight:600;color:#007b72}
@media(max-width:820px){main{grid-template-columns:1fr}#result{min-height:unset}figure{padding:5px}}
</style>
<header>THOMSON PROBLEM &nbsp; / &nbsp; N = 22</header>
<h1>Reconstructing the sphere from 41 products</h1>
<p>One order works for the tetrahedral candidate and all 47 unresolved meshes in this checkpoint.</p>
<main><figure>%%SVG%%<figcaption><span>41 measured pairs</span><span>8 other shared edges</span></figcaption></figure>
<article><label for="step" id="label">Reconstruction step</label><input id="step" type="range" min="0" max="20" value="20">
<div class="bar"><button id="restart">Start</button><button id="prev">Back</button><button id="next">Next</button><button id="all">All</button></div>
<div id="result" aria-live="polite"></div><p id="stats"></p><small>The drawing shows incidence. The lengths and angles here have no metric meaning. The outer boundary is a hexagonal face. The 11 varying diagonals are omitted.</small>
<p>At every step, two projections onto known unit vectors and the positive signed volume fix the new point. All other products are then determined.</p></article></main>
<script>
const P=%%P%%, S=%%S%%, $=s=>document.getElementById(s);
function draw(k){
 $('step').value=k;$('label').textContent='Step '+k+' of 20';
 $('prev').disabled=k===0;$('next').disabled=k===20;
 document.querySelectorAll('[data-k]').forEach(x=>{let i=+x.dataset.k;x.classList.toggle('inactive',i>k&&i<=20);x.classList.toggle('current',i===k)});
 P.forEach((v,i)=>$('v'+i).setAttribute('class',''));
 let [v,a,b]=k?S[k-1]:[-1,4,5];
 $('v'+a).setAttribute('class','base');$('v'+b).setAttribute('class','base');
 if(k)$('v'+v).setAttribute('class','new');
 $('focus').setAttribute('points',k?[v,a,b].map(i=>P[i].join(',')).join(' '):'');
 $('result').innerHTML=k?'<h2>Add vertex '+v+'</h2>Use the products of '+v+' with '+a+' and '+b+'. The ordered triangle ('+v+', '+a+', '+b+') fixes the sign.':'<h2>Fix vertices 4 and 5</h2>Measure their inner product. Rotate vertex 4 onto the first coordinate axis and place 5 in the first two coordinates.';
 $('stats').textContent=(k+2)+' of 22 vertices · '+(2*k+1)+' of 41 products';
}
$('step').oninput=e=>draw(+e.target.value);$('restart').onclick=()=>draw(0);$('prev').onclick=()=>draw(+$('step').value-1);$('next').onclick=()=>draw(+$('step').value+1);$('all').onclick=()=>draw(20);draw(20);
</script></html>"""
(HERE/'chart.html').write_text(page.replace('%%SVG%%','\n'.join(svg())).replace('%%P%%',json.dumps(P)).replace('%%S%%',json.dumps(STEPS)))
