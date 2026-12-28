# SPDX-License-Identifier: 0BSD
"""Check the standalone instrument against enumerated input corners."""
from itertools import product
from pathlib import Path
from random import Random
import shutil
from playwright.sync_api import sync_playwright

rng = Random(86)
with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path=shutil.which("chromium"))
    page = browser.new_page(viewport={"width": 375, "height": 820})
    errors = []
    page.on('pageerror', lambda e: errors.append(str(e)))
    page.goto(Path('docs/echo/index.html').resolve().as_uri())
    def read(s):
        return page.locator('#'+s).inner_text()
    assert read('peak') == '400 mV'
    assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
    page.click('#apart')
    assert read('peak') == '1000 mV'
    page.click('#start')
    assert read('witness') == 'Reach 400 mV at sample 7'
    page.click('#empty')
    assert read('peak') == '0 mV'
    page.click('#add')
    page.click('.remove')
    page.fill('#N', '-1')
    assert page.locator('#result').is_hidden()
    for i in range(60):
        rows = [(rng.randrange(5), rng.randint(-2000,2000)) for _ in range(i%9)]
        n = i%6
        B = [0,1,400,100000][i%4]
        page.evaluate('([r,n,b])=>{preset(r,n);$("B").value=b;update()}',[[[d,k/1000] for d,k in rows],n,B])
        # Enumerate source values indexed by delay without combining gains.
        def peak(t):
            return max(abs(sum(k*x[d] for d,k in rows if d<=t)) for x in product((-B,B),repeat=5))
        assert float(read('peak').split()[0]) == peak(4)/1000
        assert float(read('witness').split()[1]) == peak(n)/1000
        table = page.evaluate('Array.from($("groups").rows,r=>Array.from(r.cells,c=>c.textContent))')
        x = {int(j):int(v) for _,_,j,v in table if j!='—'}
        assert all(abs(v)<=B for v in x.values())
        assert sum(k*x.get(n-d,0) for d,k in rows) == peak(n)
    assert not errors, errors
    print('Echo desk passed 60 enumerated cases, witness checks and mobile presets')
    browser.close()
