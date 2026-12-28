# SPDX-License-Identifier: 0BSD
from playwright.sync_api import sync_playwright
from pathlib import Path
with sync_playwright() as p:
 b=p.chromium.launch(channel='chrome')
 t=b.new_page()
 t.goto(Path('docs/chain/index.html').resolve().as_uri())
 for width in [375,1200]:
  t.set_viewport_size({'width':width,'height':810})
  for i,v in enumerate(['5 mV','13 mV','1 mV']):
   t.locator('button').nth(i).click()
   assert t.inner_text('#peak')==v and t.evaluate('document.documentElement.scrollWidth<=innerWidth')
 t.locator('button').first.click()
 t.fill('#x','0.25')
 t.fill('#s','0.1')
 assert t.inner_text('#peak')=='2 mV'
 t.fill('#s','0')
 assert t.is_hidden('#result')
 print('pass')
