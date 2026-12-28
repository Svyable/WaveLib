<!-- SPDX-License-Identifier: CC0-1.0 -->
# Pages and proof evidence

The Pages workflow builds an ephemeral copy of `docs/`, discovers declarations in tracked project Lean sources, and writes `catalog.json` to that artifact. Nothing commits generated catalog files back to the repository. A Lean-only main update triggers the cheap site build, even without a docs edit. Docs-only commits do not trigger the Lean workflow.

Local preview:
```sh
node --test docs/model.test.mjs docs/catalog.test.mjs
mkdir -p /tmp/wavelib-site
cp -a docs/. /tmp/wavelib-site/
node docs/generate-catalog.mjs . /tmp/wavelib-site/catalog.json "$(git rev-parse HEAD)"
python3 -m http.server --directory /tmp/wavelib-site 8000
```

Metadata in `catalog-meta.json` is optional explanatory text. Source inventory is conservative and does not parse every Lean macro. A receipt in `receipts.json` must identify an actual proof commit and CI run; its exact Git blob hash and dependency pin blobs are checked against the source. Any change that invalidates those hashes displays only a source-discovered status and a separate historical link. Do not manually mark new declarations as verified before a real proof check and replay. A pinned successful snapshot is not a claim that the current repository target was rechecked.

Lean verification remains available separately in the path-scoped proof workflow and by manual dispatch. The site workflow does not run Lean or turn a source-discovered declaration into a theorem verdict.
