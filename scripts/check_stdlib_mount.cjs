// Exercise native search and same-version navigation on the assembled Pages mount.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
'use strict';
const assert = require('node:assert/strict');
const {chromium} = require('playwright-core');

async function check(executablePath, origin, current, ...retained) {
    assert.match(origin, /^http:\/\/127\.0\.0\.1:[0-9]+$/);
    const browser = await chromium.launch({executablePath, headless: true});
    try {
        const page = await browser.newPage();
        page.setDefaultTimeout(10000);
        const errors = [];
        await page.route('**/*', route => new URL(route.request().url()).origin === origin
            ? route.continue() : route.abort());
        page.on('pageerror', error => errors.push(error.message));
        const root = origin + '/Qleisli/';
        await page.goto(root + 'v0.3.1/api/stdlib/modules/std/transform.html#qft-public');
        await page.locator('#qft-public:target').waitFor({state: 'attached'});

        for (const version of [current, ...retained]) {
            assert.match(version, /^v[0-9]+\.[0-9]+\.[0-9]+$/);
            const prefix = root + version + '/';
            const book = prefix + 'reference/api-reference.html';
            const api = prefix + 'api/stdlib/';
            const transform = api + 'modules/std/transform.html';
            const assets = new Set();
            const observe = response => {
                const url = response.url();
                if (url.includes('/api/stdlib/assets/') && response.ok()) assets.add(url);
            };
            page.on('response', observe);
            await page.goto(book);
            await page.locator('a[href$="api/stdlib/index.html"]').first().click();
            assert.equal(page.url(), api + 'index.html');
            await page.locator('a[href$="search.html"]').first().click();
            assert.equal(page.url(), api + 'search.html');
            const input = page.getByLabel('Search declarations');
            const results = page.locator('.result:not([hidden]) a');
            await input.fill('"qft2"');
            assert.deepEqual(await results.allTextContents(), ['std::transform::qft2']);
            await input.fill('"qft"');
            assert.deepEqual(await results.allTextContents(),
                ['std::transform::qft', 'std::transform::qft2', 'std::transform::qft3']);
            await results.first().click();
            assert.equal(page.url(), transform + '#decl-qft');
            await page.locator('#decl-qft:target a[href*="source/std/transform.html#"]').click();
            const source = new URL(page.url());
            assert.equal(source.origin + source.pathname, api + 'source/std/transform.html');
            assert.match(source.hash, /^#L[1-9][0-9]*$/);
            assert.match(await page.locator(source.hash).innerText(), /\bunitary\s+fn\s+qft\b/);
            await page.goto(transform + '#decl-qft2');
            await page.locator('#decl-qft2:target a[href$="evidence.html#lean-proof"]').click();
            assert.equal(page.url(), api + 'evidence.html#lean-proof');
            await page.locator('#lean-proof:target a[href$="transform.html#decl-qft2"]').first().click();
            assert.equal(page.url(), transform + '#decl-qft2');
            await page.goto(api + 'index.html');
            await page.getByRole('link', {name: 'Back to the Qleisli Book', exact: true}).click();
            assert.equal(page.url(), book);
            page.off('response', observe);
            assert.deepEqual(assets, new Set([api + 'assets/qlidoc.js', api + 'assets/qlidoc.css']));
        }
        assert.deepEqual(errors, []);
        console.log(JSON.stringify({browser: browser.version(), current, retained: ['v0.3.1', ...retained],
            search: 'std::transform::qft', proof: 'std::transform::qft2', status: 'passed'}));
    } finally {
        await browser.close();
    }
}

check(...process.argv.slice(2)).catch(error => {
    console.error(error);
    process.exitCode = 1;
});
