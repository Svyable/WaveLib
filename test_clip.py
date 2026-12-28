# SPDX-License-Identifier: 0BSD
import os
from pathlib import Path
from playwright.sync_api import sync_playwright

with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path=os.getenv("CHROME"))
    page = browser.new_page(viewport={"width":375,"height":850})
    page.goto(Path("docs/clip/index.html").resolve().as_uri())
    def check(q, p):
        assert page.inner_text("#q") == q and page.inner_text("#p") == p
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    check("-4","6")
    assert "8 mV ≤ 8 mV" in page.inner_text("#detail")
    page.click("text=Positive overload")
    check("6","6")
    page.click("text=Aligned rail")
    check("4","4")
    page.fill("#l","0")
    check("0","0")
    page.fill("#s","0")
    assert page.is_hidden("#results")
    page.fill("#s","0.003")
    page.fill("#l","0.005")
    page.fill("#x","-0.009")
    check("-0.006","0.006")
    page.set_viewport_size({"width":1200,"height":900})
    check("-0.006","0.006")
    browser.close()
print("Rail check passed")
