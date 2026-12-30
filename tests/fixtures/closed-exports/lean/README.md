# Pinned Lean sidecar source (data only)

`Pilot.lean` and `lean-toolchain` are exact copies of files in the owner's
[UnifyWeaver Lean sidecar](https://github.com/s243a/UnifyWeaver/tree/37a1e1bfafe4729261badd686a0d2bcbab498ce8/src/unifyweaver/targets/lean_sidecar_assets),
commit `37a1e1bfafe4729261badd686a0d2bcbab498ce8` (reviewed PR #4718 head).
They supply source context for `Pilot.fact_base`; Maraca never loads or runs them.

| File | Bytes | SHA-256 |
|---|---:|---|
| Pilot.lean | 14739 | e31467342544a6aa6f42a827edc85aef31a8089b4cff0624d3ff6dd2dc173936 |
| lean-toolchain | 25 | 55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea |

Git blobs are `6a73b00557c5650e8fced18e8d211c0718d23bf7` and
`7aca1d8a939cc24c413eddd793671cdce7070b74` respectively at that revision.
Preserve exact bytes. These pins are not attestation, elaboration,
dependency closure or mapping approval.
