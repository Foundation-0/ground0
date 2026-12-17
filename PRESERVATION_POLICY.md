# Commit Preservation Policy

Ground Zero is a provenance ledger. Its entire value rests on one promise: **the commit it cites today is the commit it will cite in ten years.** This policy states how that promise is kept and what maintainers of originating repositories are asked to do.

## Why originating commits must never be squashed, rewritten or pruned

A Git commit SHA is a content hash over the tree, the parent chain, the author and committer metadata and the message. Change any of those and the SHA changes. Squashing, rebasing, force-pushing, filtering history or deleting the last branch that contains a commit does not merely move the result - it makes the cited object unreachable, and Git garbage collection eventually destroys it.

When that happens to an anchored commit:

- every permalink in this ledger resolves to a 404;
- the recorded author and committer timestamps can no longer be independently confirmed;
- the priority claim - who published what, and when - loses its evidence;
- and a verification receipt that names an exact SHA can no longer be replayed against the artifact it audited.

A squash merge is the most common cause. It replaces a reviewed commit with a brand-new one, and the original becomes unreachable as soon as the pull-request branch is deleted. The five theorem packages in this ledger were audited at their pull-request head commits and then squash-merged to `main`; their preservation tags pin the merged `main` commits, whose package trees are byte-identical to the audited heads. The first four tags were re-pointed once from the audited head; the `pi-packing-covering-dichotomy` tag was created directly on its merged commit. The audited heads remain reachable at `refs/pull/<n>/head` (the first four keep their original anchor comments there; the fifth package's anchor comment sits on its merged commit), so both the audited artifact and its published form stay recoverable.

## Layer 1 - the immutable originating commit

Each entry records:

- `origin_commit_sha` - the full 40-character lowercase hex SHA, never an abbreviation;
- `author_date_utc` and `committer_date_utc` - both ISO-8601 UTC timestamps;
- `original_published_utc` - the first-publication timestamp, taken to be the author date;
- `origin_commit_url` - a commit permalink built from the repository and the full SHA;
- `key_file_permalinks` - blob permalinks pinned to the same SHA.

No link in this ledger resolves against a moving branch name.

## Layer 2 - annotated preservation tags

For every entry a tag object named `preserve/ground0/<slug>` is created directly through the GitHub Git Data API:

```text
POST /repos/<owner>/<repo>/git/tags
  tag     = preserve/ground0/<slug>
  object  = <40-char originating commit SHA>
  type    = commit
  message = PRESERVATION-CRITICAL: provenance anchor cited by Foundation-0/ground0 (<topic>).

POST /repos/<owner>/<repo>/git/refs
  ref = refs/tags/preserve/ground0/<slug>
  sha = <SHA of the tag object created above>
```

The tags are **annotated**, not lightweight. An annotated tag is a first-class Git object with its own message, tagger and date, and it holds a reference to the commit. That reference keeps the commit reachable independently of every branch. Deleting a branch, rewriting `main` or closing a pull request cannot orphan a tagged commit.

Tag creation is idempotent: an existing `preserve/ground0/<slug>` ref is left untouched. The single recorded exception is the one-time merge re-anchoring of the four theorem-package tags described above; no other tag is ever moved or force-updated.

## Layer 3 - repository labels and commit anchor comments

Every originating repository carries a label:

- name `preservation-critical`
- color `#B60205`
- description `Preservation-critical provenance anchor cited by Foundation-0/ground0`

Every originating commit carries a `PRESERVATION ANCHOR` comment naming this ledger, the tags that depend on the commit, and the topic directories that cite it. The comment is posted only when no existing comment on that commit already references this ledger, so re-running the anchor process never produces duplicates.

The purpose is to put the warning where the decision is made. A maintainer about to rewrite history encounters it on the commit itself, not in a document elsewhere.

## Layer 4 - the content-addressed ledger

The `entries` in `PROVENANCE_MANIFEST.json` form the canonical sorted union of every per-topic `PROVENANCE.json`. The `pull_request_dossiers` inventory records pinned sources and verification counts for dossiers outside the ledger entry totals. `SHA256SUMS` records the SHA-256 of every tracked file except itself. CI checks the ledger with `scripts/verify_ground0.py`, checks the file digests with `sha256sum -c SHA256SUMS`, and validates the generated dossier index during the Pages build.

The verifier also enforces disclosure hygiene: it rejects internal tracking identifiers, personal filesystem paths, credential-shaped strings and local addresses, and it requires every referenced GitHub repository to appear in the manifest's vetted public allowlist. A repository that is not on that allowlist cannot be linked at all.

## What maintainers are asked to do

- Treat any commit carrying a `preserve/ground0/*` tag as immutable.
- Do not delete, move or force-update those tags.
- Do not squash, rebase, filter or force-push over an anchored commit.
- If history must change, add a new commit and let the ledger record the new one alongside the old; do not erase the old.
- If a repository is to be archived or transferred, keep the tags. Archiving preserves them; deletion does not.

## Public-only rule

Only public repositories are referenced. Every originating repository is confirmed to report `isPrivate == false` before it is linked, tagged or commented on, and the verifier re-checks every GitHub link against the resulting allowlist on every run. Private repositories are never named, linked or described.

## Honest state accounting

The ledger records where a result actually is, not where it is hoped to be. An entry whose originating commit is a pull-request head is marked `pull-request-head-pending-merge` and is displayed as pending in every index. It is never presented as merged. Novelty tiers and scope boundaries follow the same rule: each entry states what was proved, what was measured, and what was not.

Back to the [overview](README.md) - [master index](INDEX.md).
