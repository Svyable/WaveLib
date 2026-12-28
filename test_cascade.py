# SPDX-License-Identifier: 0BSD
"""Independent corner enumeration through sequential stages and displayed witness."""
from itertools import product
from pathlib import Path
from random import Random
from fractions import Fraction
import shutil
from playwright.sync_api import sync_playwright
rng = Random(86)

def direct(x, n, a, b, d, c, g):
    def stage(x, taps, delays):
        return [sum(k*x[j-i] for i,k in zip(delays,taps) if j>=i) for j in range(n+1)]
    y = stage(x,a,range(len(a)))
    z = stage(y,b,range(len(b)))
    return g*stage(z,c,d)[n]

with sync_playwright() as pw:
    browser=pw.chromium.launch(executable_path=shutil.which('chromium'))
    page=browser.new_page(viewport={'width':375,'height':812})
    errors=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.goto(Path('docs/cascade/index.html').resolve().as_uri())
    def read(s):
        return page.locator('#'+s).inner_text()
    assert read('peak')=='850 mV'
    assert page.evaluate('document.documentElement.scrollWidth<=innerWidth')
    page.click('#apart')
    assert read('peak')=='1650 mV'
    page.click('#start')
    assert read('target')=='Reach +450 mV at sample 0'
    page.click('#silent')
    assert read('peak')=='50 mV'
    page.fill('#d','3')
    assert page.locator('#results').is_hidden()
    page.click('#cancel')
    page.fill('#l','850')
    assert read('status')=='Exactly at limit'
    page.fill('#a','1.005')
    assert page.locator('#results').is_hidden()
    page.set_viewport_size({'width':1200,'height':880})
    for case in range(64):
        coeff=lambda: rng.randint(-200,200)
        a=[coeff(),coeff()]
        b=[coeff(),coeff()]
        c=[coeff() for _ in range(case%5)]
        d=[rng.randrange(4) for _ in c]
        g=coeff()
        B=[0,1,200,100000][case%4]
        M=case%7
        n=case%6
        fmt=lambda arr: ','.join(str(k/100) for k in arr)
        fields=dict(a=fmt(a),b=fmt(b),c=fmt(c),d=','.join(map(str,d)),g=str(g/100),x=B,m=M,n=n)
        page.evaluate('v=>{for(const [k,x] of Object.entries(v))$(k).value=x;update()}',fields)
        def peak(t):
            return Fraction(max(abs(direct(x,t,a,b,d,c,g)) for x in product((-B,B),repeat=t+1)),10**8)+M
        assert Fraction(read('peak').split()[0])==peak(5)
        assert Fraction(read('target').split()[1])==peak(n)
        rows=page.evaluate('Array.from($("rows").rows,r=>Array.from(r.cells,c=>c.textContent))')
        x=[0]*(n+1)
        for _,_,j,v in rows:
            if j!='—':
                assert 0<=int(j)<=n and abs(int(v))<=B
                x[int(j)]=int(v)
        assert Fraction(direct(x,n,a,b,d,c,g),10**8)+M==peak(n)
    assert not errors, errors
    browser.close()
    print('PASS 64 direct cascade corner comparisons, startup and global peaks, 64 witnesses, mobile presets and validation')
