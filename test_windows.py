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
   assert t.is_visible('#result'), t.inner_text('#bad')
   assert t.inner_text('#peak')==v and t.evaluate('document.documentElement.scrollWidth<=innerWidth')
 t.locator('button').first.click()
 assert 'misses 1 mV' in t.inner_text('#gap')
 assert t.locator('#trace div').first.locator('code').all_text_contents()==['1','0','-1']
 t.locator('button').nth(1).click()
 assert 'adds 2 mV' in t.inner_text('#gap')
 t.fill('#s','0')
 assert t.is_hidden('#result')
 t.select_option('#mode','full')
 t.fill('#l','10')
 t.fill('#s','0.01')
 assert 'Over ' in t.inner_text('#bad')
 t.fill('#l','1')
 t.fill('#s','0.5')
 t.get_by_text('+ Stage',exact=True).click()
 assert t.locator('#trace div').count()==5
 t.get_by_text('− Stage',exact=True).click()
 assert t.locator('#trace div').count()==4
 t.locator('button').nth(3).click()
 assert t.inner_text('#peak')=='1 mV'
 assert '1,162,261,467' in t.inner_text('#words') and '153,111' in t.inner_text('#words')
 assert '1,155 transitions' in t.inner_text('#compressed') and '39 states' in t.inner_text('#compressed')
 t.locator('summary').click()
 assert t.locator('#layers tr').count()==19
 assert t.locator('#layers tr').last.locator('td').all_text_contents()==['19','5523','3']
 assert t.locator('#trace div').count()==20
 t.set_viewport_size({'width':375,'height':810})
 assert t.evaluate('document.documentElement.scrollWidth<=innerWidth')
 t.select_option('#mode','online')
 assert '19 seed steps' in t.inner_text('#seed')
 assert '0 search transitions' in t.inner_text('#words')
 assert '1 branch cut' in t.inner_text('#compressed')
 t.get_by_text('9 differences',exact=True).click()
 assert '838 duplicate' in t.inner_text('#compressed') and '24 branches' in t.inner_text('#compressed')
 assert t.inner_text('#peak')=='1 mV'
 assert t.evaluate('document.documentElement.scrollWidth<=innerWidth')
 t.select_option('#mode','adaptive')
 assert t.is_visible('#result'), t.inner_text('#bad')
 assert '3 search transitions' in t.inner_text('#words')
 assert '10 probe steps' in t.inner_text('#progress')
 assert 'After 1 read: 1 mV' in t.inner_text('#progress')
 assert t.inner_text('#peak')=='1 mV'
 assert t.evaluate('document.documentElement.scrollWidth<=innerWidth')
 print('Window Desk adaptive checks passed')
 t.goto(Path('docs/windows/index.html').resolve().as_uri()+'#anytime')
 t.reload()
 for width in [375,1200]:
  t.set_viewport_size({'width':width,'height':810})
  t.fill('#budget','0')
  assert '0 ≤ true peak ≤ 1 mV' == t.inner_text('#interval')
  assert 'Transition cap' in t.inner_text('#status')
  assert t.is_hidden('#gap') and t.is_visible('#certificate')
  assert t.evaluate('document.documentElement.scrollWidth<=innerWidth')
  t.fill('#eps','1')
  assert 'Within tolerance' in t.inner_text('#status')
  t.fill('#eps','0')
  t.fill('#budget','3')
  assert t.inner_text('#status')=='Exact · gap 0 mV'
  assert t.inner_text('#peak')=='1 mV'
  assert '3 search transitions' in t.inner_text('#words')
  assert t.evaluate('document.documentElement.scrollWidth<=innerWidth')
  t.fill('#budget','-1')
  assert t.is_hidden('#result')
 print('Anytime budget and gap controls passed')
