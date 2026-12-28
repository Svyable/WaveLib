# SPDX-License-Identifier: 0BSD
from playwright.sync_api import sync_playwright
from pathlib import Path
with sync_playwright() as p:
 b=p.chromium.launch(channel='chrome')
 t=b.new_page()
 t.goto(Path('docs/windows/index.html').resolve().as_uri())
 for width in [375,1200]:
  t.set_viewport_size({'width':width,'height':810})
  for i,v in enumerate(['2 mV','2 mV','12 mV']):
   t.locator('button').nth(i).click()
   assert t.inner_text('#peak')==v and t.evaluate('document.documentElement.scrollWidth<=innerWidth')
 t.locator('button').first.click()
 assert 'misses 1 mV' in t.inner_text('#gap')
 assert t.locator('#trace div').first.inner_text().split()==['-1','0','1'] or t.locator('#trace div').first.locator('code').all_text_contents()==['-1','0','1']
 t.locator('button').nth(1).click()
 assert 'adds 2 mV' in t.inner_text('#gap')
 t.fill('#s','0')
 assert t.is_hidden('#result')
 t.fill('#s','0.01')
 assert '100,000' in t.inner_text('#bad')
 t.fill('#s','0.5')
 t.get_by_text('+ Stage',exact=True).click()
 assert t.locator('#trace div').count()==5
 t.get_by_text('− Stage',exact=True).click()
 assert t.locator('#trace div').count()==4
 print('Window Desk checks passed')
