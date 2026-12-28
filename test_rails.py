# SPDX-License-Identifier: 0BSD
"""Compare the drive ceiling to corner enumeration of the sequential filters."""
from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
import shutil
from playwright.sync_api import sync_playwright

rng = Random(81)

def stage(x, taps, delays):
    return [sum(h*x[n-d] for h,d in zip(taps,delays) if n>=d) for n in range(len(x))]

with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=shutil.which('chromium'),args=['--disable-gpu'])
    page=browser.new_page(viewport={'width':375,'height':812})
    errors=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.goto(Path('docs/rails/index.html').resolve().as_uri())
    def read(k):
        return page.locator('#'+k).inner_text()
    assert read('best')=='0.75×' and '32 mV' in read('noise')
    assert 'Filter A' in read('unity') and '100 mV' in read('unity')
    assert page.evaluate('document.documentElement.scrollWidth<=innerWidth')
    page.click('#tie')
    assert 'Filter A + Filter B' in read('constraint')
    page.click('#zero')
    assert read('best')=='4×'
    page.fill('#d','0')
    assert page.locator('#results').is_hidden()
    page.click('#reset')
    page.fill('#la','0')
    assert read('best')=='0×' and not read('noise')
    page.set_viewport_size({'width':1180,'height':850})
    for case in range(48):
        taps=lambda:[rng.randrange(-4,5) for _ in range(2)]
        a,b,c=taps(),taps(),taps()
        d=[0,rng.randrange(3)]
        B=case%7
        limits=[rng.randrange(0,26) for _ in range(3)]
        cap=case%5
        peak=[0,0,0]
        for x in product([-B,B],repeat=5):
            y=stage(x,a,[0,1])
            z=stage(y,b,[0,1])
            w=stage(z,c,d)
            peak=[max(old,max(map(abs,s))) for old,s in zip(peak,[y,z,w])]
        best=min([F(cap)]+[F(l,p) for l,p in zip(limits,peak) if p])
        csv=lambda a:','.join(map(str,a))
        fields=dict(a=csv(a),b=csv(b),c=csv(c),d=csv(d),la=limits[0],lb=limits[1],lc=limits[2],x=B,cap=cap)
        page.evaluate('v=>{for(const [k,x] of Object.entries(v))$(k).value=x;update()}',fields)
        assert F(read('best')[:-1])==best
        if best:
            assert F(read('noise').split()[-2])==F(24)/best
        rows=page.evaluate('Array.from($("budget").rows,r=>Array.from(r.cells,c=>c.textContent))')
        assert [F(row[1]) for row in rows]==[best*p for p in peak]
    assert not errors, errors
    browser.close()
    print('PASS 48 networks, 1536 signed input corners, prefix peaks, optimal noise, ties, zero limits and mobile presets')
