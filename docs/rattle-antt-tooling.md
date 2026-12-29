# Optional Rattle and AnTT tools

Maraca-PL needs **SWI-Prolog only** for its syntax and bounded rewrite checks.
None of the tools below is installed, downloaded or invoked by its normal
commands. Choose an optional tool according to what you intend to establish.

| Route | Best for | What it does not establish |
|---|---|---|
| Maraca-PL | Fast local syntax, fragment-specific rewrite and counterexample checks | A general proof or acceptance by the Rattle compiler |
| Official native Rattle build | Building Rattle programs and checking their contracts through the intended compilation/proof workflow | Correctness of the compiler executable itself or absence of resource failures |
| Official standalone AnTT build | Checking mathematical definitions and proofs in `.antt` projects without building the Rattle compiler | Correctness of an associated Rattle program merely because a pure lemma checks |
| Community Rattle toolchain | Avoiding the lengthy compiler bootstrap for experiments on supported machines | An independently authenticated proof run, or verified provenance just from a checksum |
| Community AnTT WebAssembly port | Learning and trying small pure proofs in a browser | Full native checker parity, independent slow-kernel replay, or compilation of Rattle programs |

The examples here use upstream commit
[`3237c1496bb7566637d2bacf51c67d8c984d4e56`](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56),
the grammar baseline in Maraca-PL's `grammar_pin/1` at the time of writing.
Recheck that predicate and the upstream instructions if the pin moves. Both
upstream projects are research software, not security-audited production
tools. See the [upstream security limitations](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md#security-considerations)
and [Rattle threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).
Use trusted inputs and an isolated, resource-limited environment. Review
scripts and verify binaries before running them. This guide is a source and
release documentation survey, not a new installation or proof receipt.

## 1. Official source: Rattle compiler and contract checking

Get the source from [Anthropic's Rattle repository](https://github.com/anthropics/rattle).
For an exact comparison with the Maraca grammar pin, a full source checkout
(no sparse omission of workspace members) is the starting point:

```sh
git clone https://github.com/anthropics/rattle.git
cd rattle
git checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
```

Read the pinned [Rattle build instructions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source)
and [bootstrap stages](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/README.md)
before allocating resources. The documented platform is Linux on x86-64 with
AVX2; a Windows x86-64 machine may use a suitable WSL2 Linux environment.
Native Windows, ARM and macOS Rattle builds are not claimed by these instructions.

At the pin, upstream lists these approximate requirements, not guarantees
for every project:

- Ordinary compiler use: 16 GiB RAM and roughly 10 GB storage, along with
  GCC, network access during setup and Bazelisk available as `bazel`.
- Source bootstrap: 32 GiB RAM and a multi-hour build (4–6 hours on 12 cores),
  Rustup/pinned toolchain, Bash 4.4+, GNU utilities (coreutils 8.31+) and
  the repository's x86 model.
- Broad test suites: 32 GiB RAM and around 100 GB storage.
- Lowering parallelism is not a universal solution for RAM: the
  [reference stage-0 notes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/reference/stage0/README.md)
  report roughly 17 GB just to resolve the standard library, independently
  of its per-job memory setting.

After installing the prerequisites, the official bootstrap commands from
the checkout's **inner** `rattle/` directory are:

```sh
cd rattle
(cd ../antt && rustup target add x86_64-unknown-linux-musl)
./bootstrap.sh
```

The output is `build/rattle`. Bootstrap builds AnTT, uses it for an initial
compiler, and rebuilds the compiler with itself until the final two optimized
outputs agree. This does not prove the compiler binary itself. Upstream's
[guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md)
covers writing crates and using Bazel with contracts and handwritten proofs.
For a proof run, use its normal proved targets and record the actual result
and configuration. An `--unproved` build skips proofs; a successful executable
from such a build cannot establish the corresponding contracts. Resource
exhaustion, FFI and platform-model assumptions still matter for proved builds.

## 2. Official source: AnTT only

Read the separate [AnTT README](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md#getting-started)
and [primer](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/primer.md).
AnTT is the proof language and checker; its native command-line program can
be built without completing the full Rattle bootstrap. This is the more
direct route for standalone mathematical lemmas.

Using the same complete upstream checkout, run from its **`antt/` directory**:

```sh
cargo build --release -p antt -p antt-core
```

The pinned docs report about 15 minutes and 9 GiB RAM for this build. That
estimate is for building, not a promise about how much memory a particular
proof needs. The source build needs Rustup and the pinned Rust nightly plus
a C compiler for the allocator. The upstream-tested environment is primarily
x86-64 Linux. Preserve the complete workspace, dependency lock, native
extensions and symlinked library sources. Do not build a partial packaged
tree as though it were the full upstream project.

The native tools are found under `target/release/` in the usual Cargo
configuration. In the root of a valid `antt-project.json` project containing
`src/Lib.antt`, a fresh source check is:

```sh
antt check --no-cache src
```

Use the built binary by full path or a deliberately selected PATH. Set the
project's exact library mounts and required native extensions; do not
authorize additional axioms merely to make a proof pass.

The official README also documents separately rechecking an elaborated
statement with the slower kernel. This uses a newly populated private
cache (not the no-cache command above):

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --show NAME "$ANTT_CACHE_DIR"
```

Replace NAME with the theorem's qualified name. Check the first command
succeeds before the second; inspect the elaborated statement and dependency
scope. `antt-core` does not read the project file, so any permitted native
extensions or axioms must be specified explicitly as documented in the
[core checker reference](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/core-checker.md).
Do not equate its output with verification of a linked executable or
with independent validation of every surrounding tool and assumption.

For work on evidence interoperability, the pinned upstream repository also
contains the [`antt-export` Cargo package](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/crates/antt-export).
It is an additional source-build target, not a feature of the normal
Maraca-PL checker. An exported session needs its own provenance, dependency,
assumption and typed-mapping review; it is not a trusted theorem by itself.

## 3. Community native binary distribution

The independent [rattle-tools/rattle-toolchain](https://github.com/rattle-tools/rattle-toolchain)
project publishes an archive and containers. Its
[v0.2.0 release](https://github.com/rattle-tools/rattle-toolchain/releases/tag/v0.2.0)
matches the upstream source pin above and lists Bazel 9.3.1. This is
**unofficial**. It avoids bootstrapping from scratch but you trust the
publisher, packaging and binary. This release reuses the compiler binary
from v0.1.0 rather than rebuilding it.

For the Linux x86-64 AVX2 archive, get
`rattle-0.2.0-linux-x86_64.tar.gz` and its checksum file from the release.
Before extracting or executing anything, compare the release's SHA-256
and verify the unpacked tree as documented. At the time of writing the
release declares:

```text
Archive: a6bd5c569f2d0d807fcdf1638fa00a08abf07a3fa051013fc587f759c2a55da7
Compiler: f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0
```

Use the pinned [installation instructions](https://github.com/rattle-tools/rattle-toolchain/blob/v0.2.0/docs/installation.md)
for the layout and Bazel setup (the document's archive example uses 0.1.0;
substitute the exact 0.2.0 asset and directory names). Prefer a per-project
Bazel module override and a temporary PATH to an unreviewed global change.
The release also documents three variants on GHCR/Docker Hub:

- `0.2.0-slim`: compile/run, no proof verification and no Bazel.
- `0.2.0-full`: proof mode by default, with published standard-library
  cache. Cached results are not evidence of a fresh independent replay.
- `0.2.0-dev`: tooling and source with a cold proof cache, more suitable
  for development; uses root inside its container by default.

Use the exact tag or immutable image digest for reproducibility. Inspect
wrapper behavior and proof mode in the [CLI docs](https://github.com/rattle-tools/rattle-toolchain/blob/v0.2.0/docs/cli.md).
Resource limits still apply; the release reports a cold standard-library
proof at about 17 GB RAM and a full image around 9.1 GB unpacked. Do not
mount unrelated personal directories or credentials into an experimental
container. A publisher checksum detects differences from those declared
bytes; it is not a proof of who built them or of compiler soundness.

The [v0.2.0 packaging script](https://github.com/rattle-tools/rattle-toolchain/blob/v0.2.0/scripts/package-toolchain.sh)
installs `rattle` and the `rattle-run`, `rattle-build`, and `rattle-check`
wrappers. It includes AnTT sources/libraries used by Rattle, but does **not**
install standalone `antt`, `antt-core` or `antt-export` binaries.
The packaging copies only selected Cargo workspace trees; for example, the
full upstream workspace lists `tools/agda2antt`, which is not copied there.
For a standalone native build, obtain the complete pinned upstream source
instead. Other community distributions may differ; check their contents
and provenance rather than assume a shared compiler pin implies identical tools.

## 4. Community AnTT in a browser (WebAssembly)

- [Try rattle-tab](https://yacinealloul.github.io/rattle-tab/)
- [Source, build instructions, comparison results and limitations](https://github.com/yacinealloul/rattle-tab)

The unofficial port builds the native `antt` checker into a Wasm module
from the upstream pin (with a platform patch). The static page supplies an
in-browser WASI adapter and library files; it checks source in a fresh
worker with the fast kernel, without sending the proof to a remote
compilation service as described by the project's documentation. It is a
convenient learning path for a small pure proof, potentially on devices
that cannot build the compiler. The hosted page and deployment are a
separate trust boundary; review them, avoid submitting sensitive source,
and do not assume a shared proof link is private.

**Limitations, not just installation requirements:**

- It does not contain the Rattle compiler, program logic or x86 execution
  model, and does not offer the separate native `antt-core` recheck.
- The patch uses a single thread and 32-bit linear memory. It removes
  native guard-page protection, memory watchdog and signal handling,
  changes allocation and stack layout, and relies on Wasm exception
  handling. Memory may grow during a check and is released when the worker
  ends. These changes enlarge the trust boundary.
- The documented module stack is 64 MiB (about 60 MiB available to the
  kernel), versus 1 GiB natively; the browser engine's own calling-stack
  limit can be much lower. Deep proofs may trap. A trap or limit means
  **no verdict**, not acceptance or a logical refutation.
- The maintainer reports typical fixture checks occupying around
  1–1.5 GiB of address space with a 2 GiB linear-memory ceiling. This is
  not measured physical RAM or a system-wide bound. The module is reported
  as 61 MB raw and 17 MB compressed. Some phones or browsers may fail to
  start or finish; native proof workloads have not thereby become small.
- Browser feature support matters (Wasm exception handling, module
  workers and other modern APIs). The published comparison was on an M3
  Pro with Chrome 159 and Node 26, not a demonstration that Android, all
  browsers, or every proof will work.

The port provides a [comparison page](https://yacinealloul.github.io/rattle-tab/verify.html)
with recorded native answers. Its README reports byte-identical core
fixture results, and six of 2,074 surface fixtures without a browser
verdict due to stack limits (five under Node). This is the maintainer's test
evidence on specified engines, **not** a general equivalence or security
proof. The port source documents how to build/serve it locally and inspect
the module digest; record the port revision, upstream revision, patch,
binary and engine if using it for an experiment.

## 5. Evidence boundary in Maraca-PL

A useful practical order is: check syntax with Maraca-PL, apply its bounded
rewrite/counterexample commands where applicable, then run an appropriate
native proof checker if a stronger claim is needed. These stages have
different meanings; no success code silently promotes one to another.

For a proof receipt, record the exact source/specification, native checker
or browser artifact, dependency/library versions and hashes, flags, allowed
axioms and extensions, cache policy, results and exit statuses. Distinguish a
deliberate false-proof rejection from a missing module, resource limit,
tool crash or timeout. Use fresh checks where claiming a replay.

Maraca's [theorem import design](rattle-theorem-imports.md) describes future
trusted mapping; [its candidate inspector](ground-inspector.md) does not
authorize a theorem. Merely installing an optional tool, passing a browser
example, or recording a digest never activates admission. Existing
syntax/rewrite/counterexample checks remain independent of every route above.
