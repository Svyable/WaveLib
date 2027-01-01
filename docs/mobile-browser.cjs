// SPDX-License-Identifier: 0BSD
// Run against the actual generated Pages artifact using a local HTTP origin.
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const http=require('node:http')
const {chromium}=require('playwright')
const site=path.resolve(process.argv[2]),lib=process.argv[3]
const wave=lib==='WaveLib'
const files=fs.readdirSync(site,{recursive:true}).filter(p=>p==='index.html'||p.endsWith('/index.html')).sort()
assert.ok(files.length>=2)
const mime={'.html':'text/html','.css':'text/css','.js':'text/javascript','.mjs':'text/javascript','.svg':'image/svg+xml','.json':'application/json'}
const server=http.createServer((req,res)=>{
 const u=new URL(req.url,'http://localhost'), prefix='/'+lib+'/'
 if(!u.pathname.startsWith(prefix)){res.writeHead(404).end();return}
 let f=path.resolve(site,decodeURIComponent(u.pathname.slice(prefix.length)))
 if(!f.startsWith(site+path.sep)&&f!==site){res.writeHead(404).end();return}
 if(fs.existsSync(f)&&fs.statSync(f).isDirectory())f=path.join(f,'index.html')
 if(!fs.existsSync(f)){res.writeHead(404).end();return}
 res.setHeader('Content-Type',mime[path.extname(f)]||'application/octet-stream')
 fs.createReadStream(f).pipe(res)
})

// One-shot decorative motion; computed style avoids timing-sensitive waits.
const checkOnce=async (loc,expected)=>{
 const css=await loc.evaluate(e=>{const c=getComputedStyle(e);return {name:c.animationName,duration:c.animationDuration,iterations:c.animationIterationCount}})
 assert.equal(css.name,expected)
 assert.equal(css.iterations,'1')
 assert.ok(parseFloat(css.duration)>0&&parseFloat(css.duration)<5,JSON.stringify(css))
}
const checkOff=async loc=>assert.equal(await loc.evaluate(e=>getComputedStyle(e).animationName),'none')
async function checkHomeMotion(page,width){
 const mark=page.locator('.brand .mark')
 assert.ok(await mark.isVisible())
 assert.ok(await mark.evaluate(e=>e.complete&&e.naturalWidth>0))
 const art=page.locator(wave?'.intro-signal':'.hero-flow')
 const trace=page.locator(wave?'.signal-trace':'.hero-flow-trace')
 assert.equal(await art.isVisible(),!wave||width>=1100)
 if(!wave||width>=1100)await checkOnce(trace,wave?'signal-sweep':'energy-flow-trace')
 await page.emulateMedia({reducedMotion:'reduce'})
 await checkOff(trace)
 assert.equal(await art.isVisible(),!wave||width>=1100)
 assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
 await page.emulateMedia({reducedMotion:'no-preference'})
}
async function checkMarkMotion(browser,origin){
 const markPage=await browser.newPage()
 try{
  await markPage.emulateMedia({reducedMotion:'no-preference'})
  await markPage.goto(origin+'mark.svg',{waitUntil:'load'})
  const trace=markPage.locator(wave?'.crest':'.flow-light')
  await checkOnce(trace,wave?'crest-signal':'flow-trace')
  await markPage.emulateMedia({reducedMotion:'reduce'})
  await checkOff(trace)
  assert.equal(await markPage.locator('svg').count(),1)
 }finally{await markPage.close()}
}
;(async()=>{
 await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve))
 const origin='http://127.0.0.1:'+server.address().port+'/'+lib+'/'
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||undefined,args:['--no-sandbox']})
 const failures=[]
 try{
 await checkMarkMotion(browser,origin)
 const page=await browser.newPage({viewport:{width:320,height:900},reducedMotion:'no-preference'})
 await page.route('**/*',route=>route.request().url().startsWith(origin)?route.continue():route.abort())
 const catalog=wave?'#catalog-grid .theorem-card':'#catalogGrid .proof-card'
 const tasks=wave?'#tasks .task':'#cards .card'
 for(const width of [320,390,1200]){
  await page.setViewportSize({width,height:900})
  for(const file of files){
   const name=file.replace(/index\.html$/,'')
   const errors=[], onerror=e=>errors.push(e.message)
   page.on('pageerror',onerror)
   try{
    await page.goto(origin+name,{waitUntil:'load'})
    if(name===''){await page.locator(catalog).first().waitFor();await checkHomeMotion(page,width)}
    if(name==='tasks/')await page.locator(tasks).first().waitFor()
    const result=await page.evaluate(()=>{
     const foot=document.querySelector('footer .project-links a[href="https://svyable.github.io/LibLib/galaxy/"]')||document.querySelector('footer a.liblib-link'),r=foot?.getBoundingClientRect()
     const overflow=document.documentElement.scrollWidth
     const offenders=[...document.querySelectorAll('body *')].filter(e=>{
      const b=e.getBoundingClientRect()
      return b.width>0&&b.right>innerWidth+1&&!e.closest('svg,.mobile-scroll,pre')&&getComputedStyle(e).position!=='absolute'
     }).slice(0,10).map(e=>[e.tagName,e.id,String(e.className),Math.round(e.getBoundingClientRect().right)])
     return {overflow,offenders,footer:foot?.textContent.trim(),href:foot?.href,width:r?.width,height:r?.height}
    })
    if(name===''){
     assert.equal(result.footer,'Explore the Svyable galaxy')
     assert.equal(result.href,'https://svyable.github.io/LibLib/galaxy/')
     const links=page.locator('footer .project-links a')
     assert.deepEqual(await links.allTextContents(),['Source','Sven Hardy Benson','Explore the Svyable galaxy'])
     assert.deepEqual(await links.evaluateAll(nodes=>nodes.map(a=>a.href)),['https://github.com/Svyable/'+lib,'https://github.com/Svyable','https://svyable.github.io/LibLib/galaxy/'])
     assert.ok(await links.evaluateAll(nodes=>nodes.every(a=>a.getBoundingClientRect().height>=44)))
    }else{
     assert.equal(result.footer,'Explore LibLib')
     assert.equal(result.href,'https://svyable.github.io/LibLib/')
    }
    assert.ok(result.width>0&&result.height>=44)
    assert.ok(result.overflow<=width+1,JSON.stringify(result))
    assert.deepEqual(errors,[])
    // Catalog and community task controls must work with the generated JSON.
    if(name===''){
     const input=page.locator(wave?'#catalog-search':'#catalogSearch')
     const count=await page.locator(catalog).count()
     assert.ok(count>0)
     await input.fill('__mobile_control_no_match__');assert.equal(await page.locator(catalog).count(),0)
     await input.fill('');assert.equal(await page.locator(catalog).count(),count)
     if(wave){
      const query='__mobile_control_no_match__';
      await page.goto(origin+'?q='+encodeURIComponent(query)+'&view=kept#catalog',{waitUntil:'load'});
      await page.waitForFunction(()=>document.querySelector('#catalog-info').textContent.startsWith('0 of '));
      assert.equal(await input.inputValue(),query);
      await input.fill('');assert.equal(await page.locator(catalog).count(),count);
      const term=await page.locator(catalog+' code.declaration').first().innerText();
      await input.fill(term);
      assert.ok(await page.locator(catalog).count()>0);
      let u=new URL(page.url());assert.equal(u.searchParams.get('q'),term);
      assert.equal(u.searchParams.get('view'),'kept');assert.equal(u.hash,'#catalog');
      await page.reload({waitUntil:'load'});await page.locator(catalog).first().waitFor();
      assert.equal(await input.inputValue(),term);
      await input.fill('');
      const family=await page.locator('#catalog-family option').nth(1).getAttribute('value');
      await page.locator('#catalog-family').selectOption(family);
      await page.locator('#catalog-status').selectOption('source-only');
      u=new URL(page.url());assert.equal(u.searchParams.get('family'),family);assert.equal(u.searchParams.get('status'),'source-only');
      await page.reload({waitUntil:'load'});
      await page.waitForFunction(()=>document.querySelector('#catalog-info').textContent.includes('declarations · source inventory'));
      assert.equal(await page.locator('#catalog-family').inputValue(),family);
      assert.equal(await page.locator('#catalog-status').inputValue(),'source-only');
      await page.locator('#catalog-family').selectOption('');
      await page.locator('#catalog-status').selectOption('');
      assert.equal(await page.locator(catalog).count(),count);
      u=new URL(page.url());assert.equal(u.searchParams.get('q'),null);assert.equal(u.searchParams.get('family'),null);assert.equal(u.searchParams.get('status'),null);
      assert.equal(u.searchParams.get('view'),'kept');assert.equal(u.hash,'#catalog');
     }
    }
    if(name==='tasks/'){
     const input=page.locator(wave?'#search':'#query')
     assert.equal(await page.locator(tasks).count(),100)
     await input.fill(wave?'W100':'E065')
     assert.ok(await page.locator(wave?'#W100':'#E065').isVisible())
     await page.locator('#clear').click()
     assert.equal(await page.locator(tasks).count(),100)
    }
    // Real instrument interaction, not just navigation.
    if(wave&&name==='programs/'){
     const stats=page.locator('#stats strong')
     const visit=async id=>{
      await page.locator('nav a[href="#'+id+'"]').click()
      await page.locator('nav a[aria-current][href="#'+id+'"]').waitFor()
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
     }
     assert.deepEqual(await stats.allTextContents(),['5','31','32'])
     await page.locator('#family').selectOption('1')
     assert.deepEqual(await stats.allTextContents(),['5','5','32'])
     await visit('sparse')
     await page.locator('#support').press('Home')
     assert.equal(await stats.first().innerText(),'0')
     await visit('haar')
     await page.locator('#block').selectOption('1')
     assert.deepEqual(await stats.allTextContents(),['4','4','0 / 15'])
     await visit('decision')
     await page.locator('#cut1').uncheck()
     assert.deepEqual(await stats.allTextContents(),['2 / 4','1','No'])
     await visit('compiler')
     await page.locator('#gain').press('End')
     assert.equal(await stats.last().innerText(),'No')
     await page.locator('#ceiling').click()
     assert.equal(await stats.last().innerText(),'Yes')
     assert.deepEqual(errors,[])
    }
    if(wave&&name==='recovery/'){
     const loss=page.locator('#actual')
     assert.equal(await loss.innerText(),'9')
     await page.locator('#largest').click()
     assert.equal(await loss.innerText(),'14')
     await page.locator('#bars button').nth(2).click()
     assert.equal(await loss.innerText(),'55/4')
     await page.locator('#optimal').click()
     assert.equal(await loss.innerText(),'9')
     await page.locator('#err').fill('-1,2,3')
     assert.ok(await page.locator('#optimal').isDisabled())
     assert.equal(await loss.innerText(),'')
     await page.locator('#three').click()
     assert.equal(await loss.innerText(),'9')
     await page.locator('#n').press('End')
     assert.equal(await page.locator('#fixed').innerText(),'128')
    }
    if(wave&&name==='inverse-scan/'){
     assert.equal(await page.locator('#verdict').innerText(),'Inconclusive')
     assert.match(await page.locator('#probe').innerText(),/Separates these two compatible candidates/)
     assert.ok(await page.locator('#baltic').isVisible());assert.ok(await page.locator('#giza').isVisible())
     await page.goto(origin+name+'#giza',{waitUntil:'load'});await page.reload({waitUntil:'load'});
     assert.equal(await page.locator('#bound').innerText(),'2')
     await page.locator('[data-case="ambiguity"]').click();assert.equal(await page.locator('#verdict').innerText(),'Inconclusive')
     await page.locator('#separated').click()
     assert.equal(await page.locator('#bound').innerText(),'3/4')
     await page.locator('#sharp').click()
     assert.equal(await page.locator('#bound').innerText(),'2')
     const download=page.waitForEvent('download')
     await page.locator('#export').click()
     assert.equal((await download).suggestedFilename(),'wavelib-inverse-scan-receipt.json')
     await page.locator('#contradiction').click()
     assert.equal(await page.locator('#verdict').innerText(),'No admissible model')
     await page.locator('#input').fill('{}')
     assert.ok(await page.locator('#export').isDisabled())
     await page.locator('#check').click()
     assert.equal(await page.locator('#verdict').innerText(),'Invalid input')
     assert.deepEqual(errors,[])
     assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
    }
    if(wave&&name==='chain/'){
     const peak=page.locator('#peak'),before=await peak.innerText()
     await page.getByRole('button',{name:'Rail overshoot'}).click()
     assert.notEqual(await peak.innerText(),before)
    }
    if(!wave&&name==='noisy/'){
     assert.equal(await page.locator('#total').innerText(),'$502.52')
     await page.locator('#bad').click();assert.equal(await page.locator('#total').innerText(),'$1,040')
    }
    // Footer is actually reachable and its visible target retains the exact URL.
    await page.getByRole('link',{name:name===''?'Explore the Svyable galaxy':'Explore LibLib',exact:true}).scrollIntoViewIfNeeded()
    assert.ok(await page.getByRole('link',{name:name===''?'Explore the Svyable galaxy':'Explore LibLib',exact:true}).isVisible())
    console.log('PASS',lib,name||'home',width,'CSS px',result.overflow)
   }catch(err){failures.push([name,width,err.message]);console.error('FAIL',lib,name,width,err.message)}
   finally{page.off('pageerror',onerror)}
  }
 }
 }finally{await browser.close();server.close()}
 assert.deepEqual(failures,[]);console.log('MOBILE_PAGES_PASS',lib,files.length,'routes',files.length*3,'viewport checks')
})().catch(e=>{console.error(e);server.close();process.exitCode=1})
