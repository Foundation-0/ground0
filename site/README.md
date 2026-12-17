<!-- SPDX-License-Identifier: Apache-2.0 -->
# Theorem showcase

A static showcase of the Ground Zero ledger, hosted Lean packages and theorem
dossiers, published to GitHub Pages.

The page is generated from the repository's own records, so it cannot drift
from the ledger:

- `PROVENANCE_MANIFEST.json` supplies the preserved entries, per-topic totals
  and the indexed source PRs with their pinned commits and verification counts.
- `packages/README.md` supplies the hosted Lean package inventory.
- `theorems/README.md` supplies the theorem-dossier index. The source PR table
  and the root README dossier totals are generated from the inventory.

No external fonts, scripts, images or trackers are used. Site assets use
relative URLs, so the page works from a repository subpath.

## Build

```bash
python3 -I -B site/build.py
```

The output lands in `site/_site/` (ignored by git). The build checks the
manifest, package inventory and generated Markdown against their source records.

After editing the source PR inventory, run `python3 -I -B site/build.py --sync-dossiers`
to refresh the dossier table and README totals before renewing checksums.

## Preview

Serve the generated folder with any static file server, for example:

```bash
python3 -m http.server -d site/_site 8000
```

Then open port 8000 in a browser.

## Deploy

`.github/workflows/pages.yml` builds the site on every pull request and deploys
it on pushes to `main`. The repository's Pages source must be set to
**GitHub Actions** (Settings, Pages). The published address is
[foundation-0.github.io/ground0](https://foundation-0.github.io/ground0/).

## Structure

- `build.py` reads the ledger records and renders the page.
- `template.html` is the page shell with build markers.
- `assets/style.css` and `assets/app.js` implement the layout and the
  search, filter, permalink and citation controls.

The page is readable without JavaScript: every record is rendered and
expandable, and only the search and filter controls need scripting.
