# Pinned standalone AnTT factorial input and evidence (data only)

The root package files are byte-for-byte copies from the positive factorial
package in the archived **AnTT-proved-factorial-3237c149.zip**, SHA-256
`9bd7e0dcb4565a743237e78d48a110fb35ffab5b3ac963df8e4a353791b02473`.
They also match the four Git blobs in [UnifyWeaver's golden fixture](https://github.com/s243a/UnifyWeaver/tree/84a61d23917affd0afb9849ec99524a82b0a030d/tests/antt_sidecar/golden):

| File | Git blob |
|---|---|
| antt-project.json | 1644280191312c60297695b4c79ff3de07288ff2 |
| src/Model.antt | dc3b1ef020aa2685e01f6a5d4928d19fa1c12f64 |
| src/Consumer.antt | 1b1a1dc06672c1167f6e31606b181012f080a210 |
| src/Lib.antt | 0b1926609421822aef31f36e026a6e6a63ae8ee9 |

All 109 inner archive SHA-256 pins were checked when staging this fixture.
The archived package input manifest and cache manifest were also checked
against their selected source/module bytes. The immutable pins in the
inspector name the files used here. The `evidence/` directory copies only:

- the exact printed Model and Consumer core texts (`controls/model_exact.core.antt`,
  `controls/consumer_exact.core.antt` in the archive);
- the three package .oantt modules from `cache/factorial/`;
- `records/factorial.inputs.json`, `records/factorial.cache.json`, and
  `records/factorial.log` (the source-check log);
- a derived four-line `factorial-base-show.txt` excerpt, the exact
  public-base and local-consumer statement lines plus their respective
  following dependency/native-answer/axiom-count lines from
  `records/factorial_proved.log`. The full log's SHA-256 is
  `8a229c4f6523639e325fda3be894f27d1d9a6bd56b38c7646d1496cc2e9a3b57`.

No dependency .oantt module, build output, full tool binary or private
absolute-path invocation log is included. The manifests record the 86
standard-library source-file digests and the complete ten-module
cache digests; this fixture cannot replay them. Never load these files
into a live proof process as a side effect of inspection.

The earlier isolated native source check and separately proved-kernel replay
are distinct observations reported in the archive. The core checker
reported the types and zero axioms/native answers for the selected
base and consumer; this is not an independent admission decision.
The source identifies Model and factorial_base as public; Consumer
and base_again are local even though their fully qualified names
are visible in the core report. The printed sealed declarations
are not the same objects as their .@unfolding helpers.

The checker build was at anthropics/rattle
`3237c1496bb7566637d2bacf51c67d8c984d4e56`, with AnTT tree
`622e065c08bc3f4300aabff45c91902fb0d28b38`, library tree
`82058a7546e6ff7d96b794b39bd4cdc6d8d00dff`, and Rust nightly
2026-08-15 (x86_64-unknown-linux-gnu). Those are reported provenance
pins, not an attested/reproduced environment. See the archive for
the original source and core controls, effective settings, full
stdlib and cache manifests, and logs. None of those sources
authorize Maraca to import or use the theorem.

Only `antt/uwfactorial.Model.factorial_base` is a closed candidate here.
The function factorial is not a proposition, factorial_suc has a
dependent binder, and all local consumer names are refused. The
inspector records a mapping proposal with AnTT std.Nat.ℕ and explicit
zero/suc terms. It never treats those as Lean Nat, Rattle native natural,
Rattle mathematical integer or machine i64.
