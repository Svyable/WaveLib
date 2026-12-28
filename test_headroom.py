# SPDX-License-Identifier: 0BSD
"""Run from repo root with Playwright Python and Chromium installed."""
import http.server, threading, functools, shutil
from playwright.sync_api import sync_playwright

handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory='docs')
with http.server.ThreadingHTTPServer(('127.0.0.1', 0), handler) as server, sync_playwright() as pw:
    threading.Thread(target=server.serve_forever, daemon=True).start()
    browser = pw.chromium.launch(executable_path=shutil.which("chromium"))
    page = browser.new_page(viewport={"width": 375, "height": 820})
    errors = []
    page.on("pageerror", lambda exc: errors.append(str(exc)))
    root = f'http://127.0.0.1:{server.server_port}/'
    page.goto(root)
    for selector, value in [('#a', '-80'), ('#amplitude', '0'), ('#amplitude', '100'), ('#gain', '400')]:
        page.locator(selector).fill(value)
    page.goto(root+'headroom/')
    def read(id):
        return page.locator('#'+id).inner_text()
    assert read('peak') == '1000 mV' and read('gainLimit') == '2×'
    assert '(-400 mV)' in read('sample')
    assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
    page.click('#hot')
    assert read('room') == 'Worst peak · 0.4 mV over'
    page.click('#quiet')
    assert read('gainLimit') == 'No gain fits'
    page.locator('input').nth(2).fill('1000')
    assert read('gainLimit') == 'Any gain'
    page.locator('input').first.fill('-1')
    assert page.locator('#results').is_hidden()
    page.click('[type=reset]')
    page.wait_for_function("document.querySelector('#peak').textContent==='1000 mV' && !document.querySelector('#results').hidden")
    for B in [0, 3, 100000]:
        for k in [-100000,-1,0,1,100000]:
            for M in [0,1,100000]:
                page.evaluate('args=>preset(args)',[B,k/1000,M,1])
                peak=max(abs(k*x+1000*e) for x in (-B,B) for e in (-M,M))
                assert float(read('peak').split()[0]) == peak/1000
                assert (read('state')=='Can exceed limit') == (peak>1000)
    assert not errors, errors
    browser.close()
    server.shutdown()
    print('Browser checks passed including 45 endpoint comparisons')
