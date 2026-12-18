# Inventory: what in ctadl suits property-based, randomized and fuzz testing

Survey for the tracking ticket `ctadl-property-testing`, stage 1. It lists
candidates; it designs no generator and no test. Each entry is refined in its
own ticket later.

- Surveyed: `ctadl-rs` at `75c8ffbbd` (origin/main, 2026-12-17), the whole
  workspace (37 crates, about 300k lines of Rust) plus `nightly/`, `scripts/`,
  `docs/`, the flake checks and the GitHub workflows.
- Citations are `ctadl-rs/<file>:<line>` at that commit.
- **Value**: H, M, L, by the bugs a harness could catch and the unit tests it
  could replace. **Effort**: S (days, the input type is already easy to
  build), M (a real generator or a reference model to write), L (a new
  generator of whole programs, an external toolchain, or triage).
- "Subsumes" names the unit tests a harness would cover. Under the tracking
  ticket's standing rule, the implementation ticket removes them once it shows
  the harness reaches their cases; a test pinning a specific regression input
  stays unless the harness provably reaches it.
- Words: "access path" is a variable plus fields or derefs; "flow path" is a
  route from a source to a sink. "Index engine" is the Ascent Datalog
  fixpoint (`ctadl index`); "query engine" answers queries over its result
  (`ctadl query`).

Contents:

1. [Existing testing](#1-existing-testing)
2. [Core datatypes](#2-core-datatypes-c) (C1–C11)
3. [Store and encodings](#3-store-and-encodings-s) (S1–S8)
4. [IR, passes and graph algorithms](#4-ir-passes-and-graph-algorithms-i) (I1–I8)
5. [Readers and binary formats](#5-readers-and-binary-formats-r) (R1–R14)
6. [Frontends and import](#6-frontends-and-import-f) (F1–F14)
7. [Flowy](#7-flowy-w) (W1–W4)
8. [CLI](#8-cli-x) (X1–X6)
9. [Index engine](#9-index-engine-e) (E1–E7)
10. [Query engine and Portcullis](#10-query-engine-and-portcullis-q) (Q1–Q6)
11. [Output, SARIF and diff tools](#11-output-sarif-and-diff-tools-d) (D1–D7)
12. [End-to-end oracles](#12-end-to-end-oracles-o) (O1–O6)
13. [Regression harness](#13-regression-harness-h) (H1–H3)
14. [Recommendation](#14-recommendation)

---

## 1. Existing testing

### 1.1 How the suites are organized

| Suite | Runs | Where | Size |
|---|---|---|---|
| Unit tests | every PR, `cargo test --workspace` (`ctadl-rs/.github/workflows/test.yml:44`) | `#[cfg(test)]` modules in `src/` | ~1,540 `#[test]` |
| Integration tests | every PR, same job | `<crate>/tests/` | ~410 `#[test]`; most in `ctadl-rs/ctadl-ascent/tests/integration/` (30 files, 348 tests) |
| Nightly regression | `cron 0 7 * * *` (`ctadl-rs/.github/workflows/nightly.yml:8`), `nix build .#checks.x86_64-linux.{regression,dex-reader-tests,jvm-reader-tests,lsm-property-tests,verus}` (`:35`) | `ctadl-rs/nightly/tests/<lang>/`, run by `cargo xtask regression` (`ctadl-rs/xtask/src/regression.rs`) | ~240 taint cases (below), plus about 30 reader and tool checks |
| Verus proofs | nightly, `checks.verus` (`ctadl-rs/flake.nix:329`, `ctadl-rs/scripts/verus.sh`) | `order-laws`, `multiset-diff`, `index-canon`, `sarif-canon` | erased by a plain cargo build |
| Benchmarks | by hand | `criterion` in `lsm`, `trie`, `ascent-tc-lsm-bench` | not tests |

`#[test]` per crate (src + tests/; total 2,093):

| Crate | Tests | Crate | Tests |
|---|---|---|---|
| ctadl-ascent | 750 (402 + 348) | ctadl-c | 317 |
| ctadl-ir | 216 | ctadl-index | 97 (index engines' 4 crates: 0) |
| xtask | 73 (+146 Cecil ports run as a check) | cil-reader | 69 |
| ctadl-pcode | 58 | ctadl-dex | 50 |
| dex-reader | 50 | ctadl-query-diff | 43 |
| jvm-reader | 41 | lsm | 38 |
| ctadl-import | 31 | ctadl-index-diff | 29 |
| trie | 26 | python-bytecode-reader | 24 |
| ctadl-lua | 22 | source-info | 20 |
| ctadl-flowy | 18 | ctadl-php | 17 |
| ctadl-frontends | 15 | immortal | 14 |
| sarif-canon | 13 | ctadl-jvm | 12 |
| pcode-reader | 12 | ctadl-python | 11 |
| ctadl-cil | 9 | diff-report | 3 |
| index-canon | 2 | multiset-diff | 1 |

Nightly taint cases (`ctadl-rs/nightly/tests/`): java 62 configs, each run as a
DEX and a JVM case; c 30 programs, each run as a pcode and a `C:` case; lua
26; php 28; python 51, each on every installed interpreter (3.8 to 3.20);
cil 15; jni 5 cases in 17 variants; android-icc 3 DroidBench specs;
pcode-facts 1. Each case is a program, a config of known answers (source lines
a flow must reach) and a Portcullis model file (`ctadl-rs/nightly/README.md`).

### 1.2 Property-based (proptest)

Only two crates use proptest; no crate uses quickcheck, `arbitrary`,
cargo-fuzz, bolero or libFuzzer. There are no fuzz targets.

- `ctadl-rs/lsm/tests/mmap_props.rs:407`: `MmapLsmMultiMap` against a `BTreeMap`
  model over random sequences of insert, flush, clear, absorb and reopen,
  under random memtable limits, level fanouts and prefix filters; every read
  checked after every step. Five properties (`multimap_matches_model` `:411`,
  `set_matches_model` `:421`, `set_with_repeats_matches_model` `:431`,
  `persistent_*` `:441`, `:451`), 32 cases each by default (`:399`), more
  through `PROPTEST_CASES`; nightly as `checks.lsm-property-tests`.
- `ctadl-rs/readers/python-bytecode-reader/tests/property.rs:286` `round_trip`:
  256 arbitrary `BytecodeFile`s, printed by a test-only serializer and parsed
  back by the reader; covers optional fields, escaped and Unicode strings,
  every constant variant, nesting.

### 1.3 Hand-rolled pseudo-random tests

Seeded LCG or xorshift generators, no shrinking. The same LCG constants are
copied in at least seven places.

- `ctadl-rs/ctadl-ir/src/cir/path.rs:260` `Lcg`, `properties` `:285`: 20k pairs of
  random access-path segment lists; normalization idempotent, a homomorphism
  of `concat`, no forbidden adjacent segments, `strip_prefix` undoes `concat`.
- `ctadl-rs/ctadl-index/src/facts.rs:2453` `agrees_with_cir_path`: 20k cases; the
  interned `facts::Path` against `cir::path` (normalize, concat,
  `prepend_segment`, `match_prefix`).
- `ctadl-rs/ctadl-ir/src/graph/tests.rs:549` `tangled_graph`: one fixed
  pseudo-random labeled graph; `sweep_reaches_what_breadth_first_reaches`
  (`:673`) compares the sweep search with BFS; `check_sweep` (`:587`) states
  its invariants.
- `ctadl-rs/ctadl-index/src/index_engine/cond_trie.rs:1571` `Lcg`:
  `the_store_reaches_the_lattice_fixpoint` (`:1678`) compares the BYODS store
  and the LSM store with a plain Ascent `lattice`, 60 cases, collapse on and
  off; `c_cond_trie.rs:1347` does the same for the parallel store.
- `ctadl-rs/ctadl-index/src/index_engine/path_group.rs:627`
  `agrees_with_a_set_model` (`:640`): `PathGroup` against `HashSet`.
- `ctadl-rs/ctadl-index/src/index_engine/hybrid_set.rs:404`
  `matches_a_set_model_across_the_threshold`: `HybridSet` against a set model.
- `ctadl-rs/source-info/src/builder.rs:177` `requests()`: 20k xorshift span requests
  against a `BTreeMap` reference (`:203`).
- `ctadl-rs/sarif-canon/src/order.rs:1914` `Gen`, `cmp_result_matches_derived_ord`
  (`:2064`): 600 rounds; `cmp_result` agrees with a derived `Ord`, is
  antisymmetric, and is `Equal` only on equal values.
- `ctadl-rs/ctadl-ascent/tests/integration/diff_query.rs:334` `Rng`: seeded
  permutations of SARIF arrays (`shuffled_arrays`, `:760`).
- `ctadl-rs/xtask/src/cil/exec.rs:1` `cil:exec`: every method of the exec fixtures
  run on .NET with random arguments and statics (`--seed`, `:89`), replayed by
  an interpreter over cil-reader's `MethodFlow`; end states must match.
  `cil:taint` (`ctadl-rs/xtask/src/cil/taint.rs:1`) replays the same random trials
  with labels and checks the index's summaries against the flows observed;
  `cil:models` (`ctadl-rs/xtask/src/cil/models.rs:405`) checks the default .NET
  models by reflection and real calls. Nightly. Inputs are random, programs
  are fixed.

### 1.4 Differential and oracle tests (fixed inputs)

Against the IR semantics (the reference implementation, `ctadl_ir::semantics`):

- `ctadl-rs/frontends/ctadl-flowy/tests/semantics.rs:18`
  `corpus_matches_the_semantics`: 22 programs in `tests/semantics/*.flowy`,
  one per rule of `ctadl-rs/docs/ir.md`, each with its whole observable in an
  `// expect:` block.
- `ctadl-rs/frontends/ctadl-flowy/tests/passes.rs:166`
  `passes_preserve_the_observable`: each IR pass and the whole pipeline keep
  the observable labeling (S18 of `docs/ir.md`), over those 22 and the 107
  `ctadl-rs/ctadl-ascent/tests/tnt/*.tnt`; allowed losses and gains declared per
  file.
- `ctadl-rs/ctadl-ascent/tests/integration/reference_parity.rs:152`
  `engines_match_the_reference_up_to_the_register`: index engine plus query
  engine against the reference on the same corpus; every difference must be
  a row of the approximations register (`ctadl-rs/docs/limitations.md`, mirrored in
  `ROWS`, `:35`) and be declared on a `// parity:` line.

Dynamic oracles (nightly): `ctadl-rs/xtask/src/oracle/mod.rs:1` runs a case for
real and compares the flows that reach its sinks with those ctadl reports;
Python under CPython with `source`/`sink` builtins (`oracle/python.rs`, every
installed version), PHP under real PHP with stubbed sinks (`oracle/php.rs`,
used at `ctadl-rs/xtask/src/regression.rs:1724`).

Readers against external tools (nightly, `cargo xtask regression`):

| Check | Where | Under test | Oracle |
|---|---|---|---|
| `dex:baksmali`, `dex:baksmali-all-opcodes` | `ctadl-rs/xtask/src/baksmali.rs:1`, `xtask/src/dex.rs:81` | dex-reader smali | baksmali |
| `dex:dexlib2-decode` | `ctadl-rs/xtask/src/dexlib2.rs:1` | decoded operands | dexlib2 |
| `dex:opcodes-replay` | `ctadl-rs/xtask/src/dex_opcodes/mod.rs:1` | `data_flow()`, `can_throw()` | ART, inputs varied one at a time (1,845 saved observations) |
| `jvm:*` (11) | `ctadl-rs/xtask/src/jvm.rs:59` | jvm-reader | javap, `jar tf` |
| `jvm:asm-flow` | `ctadl-rs/xtask/src/asm_flow/mod.rs:1` | jvm-reader dataflow | ASM `Frame.execute` |
| `jvm:opcodes` | `ctadl-rs/xtask/src/jvm_opcodes/mod.rs:1` | jvm-reader dataflow | each opcode run on the JVM |
| `cil:goldens`, `cil:cecil-compare`, `cil:symbols` | `ctadl-rs/xtask/src/cil.rs:15` | `cil-dump` | Mono.Cecil, byte-identical |
| `cil:cecil-tests` | `ctadl-rs/xtask/src/cil/cecil_tests/mod.rs:1` | cil-reader | 146 ports of Cecil's tests |
| `malformed` (17) | `ctadl-rs/xtask/src/cil/cecil_tests/malformed.rs:963` | cil-reader on hand-broken images | error or partial read, no crash |
| `cil:flow` | `ctadl-rs/xtask/src/cil/flow.rs:1` | flow layer | invariants 7.1–7.9 on every corpus method |
| `cil:frontend` | `ctadl-rs/xtask/src/cil/frontend.rs:1` | ctadl-cil | every assembly imports and verifies |
| `checksarif` | `ctadl-rs/xtask/src/sarif.rs:1` | every case's SARIF | SARIF 2.1.0 schema, Multitool |
| `apk:report-invariants` | `ctadl-rs/xtask/src/apk.rs:45` | `ctadl report` on an APK | census sums, CHA ⊇ RTA, two runs byte-identical |
| DuckDB check | `ctadl-rs/xtask/src/diff_sql.rs:114` | `ctadl diff-index` counts | `GROUP BY` and full outer join over the same parquet |
| `--compare-paths` | `ctadl-rs/xtask/src/regression.rs:362` | admissible access paths | an earlier run |
| `ctadl-vs-baseline.sh` | `ctadl-rs/nightly/scripts/ctadl-vs-baseline.sh:1` | every query the suite runs | a baseline build, via `diff-query` (opt-in) |

Differential `cargo test`s: python-bytecode-reader against CPython `dis`
(`ctadl-rs/readers/python-bytecode-reader/tests/differential.rs:95`
`differential_round_trip`, `:227` `differential_pyc`, `:175` opt-in
`differential_files`); dex-reader's opcode table against dexlib2
(`ctadl-rs/readers/dex-reader/tests/dexlib2_opcodes.rs:163`); cil-reader
`every_opcode_holds_the_invariants`, exhaustive over 219 opcodes
(`ctadl-rs/readers/cil-reader/crates/cil-reader/src/flow/opcode_tests.rs:906`, with
`:922`, `:933`); the JSON-to-DSL model migrator against the frozen answers of
the retired JSON matcher (`ctadl-rs/ctadl-ascent/tests/integration/migration_equivalence.rs`,
11 tests).

Determinism and metamorphic tests: `ir_does_not_depend_on_string_hash_seed`
(`ctadl-rs/frontends/ctadl-python/tests/hash_seed.rs:21`, 8 `PYTHONHASHSEED`s, one
program); `output_does_not_depend_on_intern_order`
(`ctadl-rs/ctadl-ascent/tests/integration/determinism.rs:295`: pre-interning in
content order and reverse order gives byte-identical graphviz, relation dumps
and SARIF, and identical indexes by `diff-index`); index engine agreement on
one C fixture (`ctadl-rs/ctadl-ascent/src/index_engine_tests.rs:90`
`parallel_engine_matches_serial`, `:138` `lsm_storage_matches_memory`, `:430`
`context_joins_agree`, `:684` `dumps_agree_across_engines`); diff tools under
shuffling, renumbering and swapping (`ctadl-rs/ctadl-index-diff/src/tests.rs:565`
`every_table_shuffled_is_identical`, `:890` `swap_is_mirror`;
`ctadl-rs/ctadl-query-diff/src/tests.rs:283` `reordered_and_renumbered_is_identical`,
`:449` `swap_is_mirror`).

### 1.5 Formal checks (Verus, nightly)

- `order-laws` (`ctadl-rs/order-laws/src/lib.rs:1`): spec-only total orders and the
  lexicographic order they induce; the vocabulary of the others.
- `multiset-diff` (`ctadl-rs/multiset-diff/src/lib.rs:266`): self-diff empty,
  swapping inputs swaps sides, exact counts, no value twice.
- `index-canon` (`ctadl-rs/index-canon/src/lib.rs:1139` `Names::build`): naming of
  instructions by their facts (`theorem_names`).
- `sarif-canon` (`ctadl-rs/sarif-canon/src/lib.rs:14`): each canonical type's order
  is total; the sort returns the unique sorted permutation; `canon_runs`
  matches its spec; the canonical form is invariant under permuting
  unordered collections and renumbering logical locations
  (`theorem_canon_invariant`); diff empty iff equal; the label-pair theorems.
  No `external_body`, `assume` or `admit`.

Gaps in the formal layer: a plain cargo build erases specs and proofs, so the
compiled code of these crates is tested only by 16 concrete unit tests and
the one xorshift test; and the SARIF parser that feeds `sarif-canon`
(`ctadl-rs/ctadl-query-diff/src/parse.rs:149` `read_runs`, ~1,000 lines) is
outside the proof.

### 1.6 What this adds up to

The workspace already has strong oracles: the IR semantics as a reference,
dynamic oracles for Python and PHP, and external tools for every bytecode
reader. What it lacks is generation: almost every oracle runs over a fixed
corpus (22 + 107 IR programs, ~240 nightly cases), there is no fuzzing of any
parser of untrusted bytes, and only two proptest suites exist. Most entries
below either put a generator in front of an existing oracle or turn a
hand-rolled LCG test into a shrinking property.

---

## 2. Core datatypes (C)

**C1. `cir::path` access-path algebra** (`ctadl-rs/ctadl-ir/src/cir/path.rs:38`
`push_normalized`, `:72` `normalize`, `:86` `classify`, `:116` `concat`, `:134`
`strip_prefix`, `:163` `rewrite_address_dest`, `:181` `location_of`). The one
normal form of access-path segments (offsets add, `#value` absorbs) and the
Void/Address/Location classification. *Property:* algebraic laws; already
idempotence, the concat homomorphism and the strip/concat round trip; missing
`concat` associativity, Void absorbing, `location_of` never an Address,
`rewrite_address_dest` gives a non-address, offset overflow. *Inputs:* segment
lists (the existing LCG grammar, widened offsets). *Subsumes:* `equations`
`:202`, `classification` `:217`, `strip_and_concat` `:231`, `address_dest`
`:246`, `properties` `:285`. **H / S.**

**C2. Access-path text syntax** (`ctadl-rs/ctadl-ir/src/cir/path_syntax.rs:100`
`parse_segment`, `:115` `parse_segments`, `:136` `parse_path`, `:227`
`write_segment`, `:281` `parse_global_access_path`, `:323` `path_to_string`).
The canonical dotted grammar with escapes, shared by flowy, Portcullis and
the CLI. *Property:* print∘parse round trip for any segment list, including
field names with `.`, `\`, `[`, `#`, `$` and arbitrary Unicode; `parse_path` =
`normalize ∘ parse_segments`; fuzz: no panic, errors of the right kind.
*Inputs:* segment lists; arbitrary strings. *Subsumes:* `round_trip` `:481`,
`global_access_paths_round_trip` `:527`, `parse_path_normalizes` `:461`,
`printing_escapes` `:469`, `escapes` `:378`, `keywords` `:448`, `error_*`
`:389`–`:441`. **H / S.**

**C3. `cir::AccessPath` and `PathSegment`** (`ctadl-rs/ctadl-ir/src/cir/mod.rs:185`,
`:368`, `new` `:1059`, `push`/`extend` `:1080`). *Property:* invariant: after
any construction the segments are normal, and the verifier's
`check_access_path` (`ctadl-rs/ctadl-ir/src/cir/verify.rs:264`) accepts exactly the
normal, non-void operands. *Inputs:* C1's segments. *Subsumes:*
`test_access_path_normalizes` (`cir/tests.rs:187`), `verify_rejects_unnormalized_path`
`:353`, `verify_rejects_misplaced_value` `:377`, `verify_rejects_void_operands`
`:395`, `verify_rejects_value_spelled_as_field` `:547`,
`verify_rejects_empty_field` `:569`. **M / S.**

**C4. `facts::Path`, the interned cons-list access path**
(`ctadl-rs/ctadl-index/src/facts.rs:194`; `from_accesses` `:263`, `content_cmp`
`:315`, `parse` `:354`, `concat` `:371`, `substitute_prefix` `:377`,
`is_extension_of` `:404`, `strip_exact_prefix` `:429`, `prefix_keys` `:457`,
`prefix_keys_wild` `:477`, serde `:577`/`:598`, `match_prefix` `:2124`). The
index engine's 4-byte access-path handle. *Property:* model-based against C1
on `Vec<PathSegment>` for every operation (today only some); `content_cmp` a
total order equal to lexicographic order on segments and independent of
intern order; Display/parse and serde round trips; `prefix_keys` and
`prefix_keys_wild` reconstruct `match_prefix`. *Inputs:* C1's segments,
interned in random orders. *Subsumes:* `agrees_with_cir_path` `:2453`,
`path_content_cmp_ignores_intern_order` `:2588`,
`path_serde_writes_the_cons_list` `:2623`, `test_substitute_prefix` `:2685`,
`test_substitute_prefix_matches_rebuild` `:2802`,
`test_substitute_prefix_comprehensive` `:2915`, `test_is_extension_of`
`:2839`, `strip_exact_prefix_is_exact` `:2893`, `test_path_round_trip_corpus`
`:3017`, `test_path_parse_normalizes` `:3053`,
`test_path_display_is_parseable` `:3088`, `prefix_keys_agree_with_match_prefix`
`:3124`. **H / M.**

**C5. Bit-packed ids** (`ctadl-rs/ctadl-index/src/facts.rs:832` `Root`, `:1088`
`PackedInsnSiteId`, `:1140` `PackedCallArg`, `:1324` `FlowVariable`, its serde
`:1481` and `content_cmp` `:1512`). *Property:* pack/unpack round trip; kind
predicates partition the space; no collisions; out-of-range parts rejected;
`content_cmp` total. *Inputs:* in-range parts plus boundary values.
*Subsumes:* `root_round_trips` `:2275`, `site_root_round_trips` `:2309`,
`site_roots_do_not_collide` `:2333`, `global_flow_variable_round_trips`
`:2359`, `call_handles_are_four_bytes_and_shown_by_content` `:2533`. **M / S.**

**C6. Interners** (`ctadl-rs/immortal/src/id.rs:345` `IdInterner`, `intern` `:478`,
`get` `:458`, `try_get` `:536`, `from_raw` `:543`; `ctadl-rs/immortal/src/lib.rs:10`
`Interner`; `ctadl-rs/ctadl-ir/src/cir/mod.rs:505` `Locals::get_or_intern`, `:576`
`rebuild_index`, `:629` `Globals::declare`). *Property:* model-based against a
`HashMap`: injective, idempotent, `get(intern(x)) = x`, `try_get` never
inserts, `from_raw` rejects unissued ids; one id per value under concurrent
interning (linearizability); `Locals` interns the same after a serde round
trip drops its name index. *Inputs:* random values and op sequences, N
threads. *Subsumes:* `interns_sized_values` (`id.rs:716`),
`interns_str_and_slices` `:733`, `try_get_never_inserts` `:757`,
`from_raw_rejects_ids_never_issued` `:769`, `concurrent_stress` `:848`,
`test_interning` (`lib.rs:175`), `test_hash_consistency` `:189`,
`test_intern_after_losing_name_index` (`cir/tests.rs:104`),
`declare_global_interns_by_name` `:525`. **M / S.**

**C7. `DecisionSet` and `Cond` lattices**
(`ctadl-rs/ctadl-index/src/index_engine/decision.rs:152`, `union` `:408`,
`intersection` `:492`, `PartialOrd` `:505`, `Lattice` `:520`, `Cond` `:586`,
`Cond::and` `:616`, `Lattice for Cond` `:639`; widening `:187`, spill `:196`).
The conditions the index engine's fixpoint joins. *Property:* lattice laws
(join associative, commutative, idempotent; `join_mut`'s bool = changed;
`partial_cmp` agrees with join; meet laws; `Cond::and` commutative with
`Always` as identity); union and intersection equal a `BTreeSet` model below
the widening bound; widening monotone. A broken law corrupts the fixpoint
silently. Note: the widen bound and spill are process-global. *Inputs:*
random decision sets of both kinds, ⊤. *Subsumes:*
`collapsing_sets_meet_at_top` `:705`, `union_is_sorted_and_interned` `:720`,
`a_handle_names_its_kind` `:740`, `coverage_is_the_join_order`
(`cond_trie.rs:1815`); `union_cache_never_returns_a_torn_entry` `:770` stays
as a concurrency test. **H / S.**

**C8. Pcode `SymbolicProp` lattice**
(`ctadl-rs/readers/pcode-reader/src/constant_propagation.rs:25`; `add`/`sub`/`ptradd`
`:95`–`:127`). *Property:* meet/join laws, Top/Bottom identities, transfer
functions monotone. *Inputs:* random lattice values. *Subsumes:* parts of
`test_constant_propagation*` `:375`, `:471`. **M / S.**

**C9. `lattice::Consistent<T>`** (`ctadl-rs/ctadl-ascent/src/lattice.rs:35`). A sticky
functional-dependency lattice. *Property:* lattice laws. No tests, and no use
outside its file was found: check whether it is dead before testing it.
**L / S.**

**C10. Small text forms and config enums.** `QueryEndpoint::labels_text` /
`labels_from_text` / `content_cmp` (`ctadl-rs/ctadl-index/src/facts/query_endpoint.rs:86`,
`:92`, `:116`); `ContextJoin` and `HybridContext` `FromStr`/`Display`
(`ctadl-rs/ctadl-index/src/index_engine/mod.rs:441`, `:452`, `:517`, `:529`);
`EscapePolicy::parse` and `Mem2Reg::parse` with `tag()`
(`ctadl-rs/ctadl-ir/src/ssa/mem2reg/mod.rs:107`, `:120`, `:166`, `:181`). *Property:*
print∘parse round trip; no panic on arbitrary strings; `content_cmp` total.
*Subsumes:* `parse_policies` (`ssa/mem2reg/tests.rs:331`), `parse_configs`
`:487`. **L / S.**

**C11. Name encodings.** JNI mangling (`ctadl-rs/ctadl-ascent/src/languages/jni.rs:532`
`mangle_component`, `:565` `long_name`): injective, output in `[A-Za-z0-9_]`,
subsumes `mangles_the_four_escapes` (`jni/tests.rs:12`),
`mangles_non_ascii_as_utf16_units` `:27`. Sub-import names
(`ctadl-rs/ctadl-frontends/src/apk_native.rs:560`, `xapk.rs:283`, `mixed.rs:118`):
injective and free of separators, no traversal; subsumes `sub_import_name_*`
(`apk_native.rs:590`–`:631`), `a_traversing_stem_cannot_escape_the_splits_dir`
(`xapk.rs:303`). `Atoms` interning in diff-query
(`ctadl-rs/ctadl-query-diff/src/atoms.rs:50` `intern_is_injective_and_stable`).
**L / S.**

---

## 3. Store and encodings (S)

**S1. IR encoding** (`ctadl-rs/ctadl-ir/src/cir/encode.rs:36` `encode_program`, `:48`
`encode_program_to`, `:98` `decode_program`, `:153` `encode_vmt`, `:160`
`decode_vmt`; serde of `Sources` `ctadl-rs/ctadl-ir/src/cir/sources.rs:226`; sorted
map in `ctadl-rs/ctadl-ir/src/cir/call.rs:1003`). The framed bitcode an import writes
and the index engine reads. *Property:* decode∘encode = id for any program
(frames break at 2,048 functions); `encode_program` and `encode_program_to`
byte-identical; deterministic bytes (VMT hash order); fuzz: truncated or
mutated bytes give `Err`, never a panic; decoded `Locals` re-intern
correctly. *Inputs:* the IR program generator (O1). *Subsumes:*
`program_round_trips_across_frames` `:172`, `a_truncated_program_does_not_decode`
`:194`, `vmt_round_trips` `:212`, `exp_variants_round_trip` `:227`,
`program_round_trips` `:263`, `serializes_as_a_sequence` (`sources.rs:293`).
**H / M** (S for the fuzz half alone).

**S2. Import store** (`ctadl-rs/ctadl-import/src/store.rs:45` `save_program_info`, `:51`
verify on save, `:136` `load_import`; `project.rs:645`, `:678`; notification
save/load in `notifications.rs`). *Property:* load∘save = id for any verified
program info; the content hash changes exactly when content changes.
*Subsumes:* `load_and_open_agree_before_any_pass_has_work_to_do`
(`ctadl-rs/ctadl-import/tests/open_import.rs:80`), `load_vmt_agrees_with_load_import`
`:294`, `save_then_load_keeps_notifications_and_descriptors`
(`notifications.rs:654`), `hash_artifact_digest_unchanged` (`project.rs:1402`).
**M / M.**

**S3. Parquet column codecs** (`ctadl-rs/ctadl-index/src/facts/parquet.rs:28`
`Encoder`, `:35` `Decoder`, `:140` `Reader`, `:177` `Writer`). *Property:*
decode∘encode = id for every `EncodeColumn` type (`Path`, `Root`,
`FlowVariable`, `CallTargetObject`, `CallDispatchKey`, `FlowEdge`,
`QueryEndpoint`, `Option<_>`), empty columns and nulls included. *Inputs:*
C4/C5 generators. *Subsumes:* `path_column_spells_each_row` `:1487`. **H / S.**

**S4. Index schema tables** (`ctadl-rs/ctadl-index/src/facts/schema.rs:24`
`try_save`, `:32` `try_load`, `:39` `try_load_or_empty`, `:70` `Table`).
*Property:* load∘save = id for random rows of every table, across row-group
boundaries; `Table::from_filename`/`from_name` round trip; fuzz: corrupt
parquet gives `Err`. *Subsumes:* `table_filenames_unique` `:301`,
`from_filename_round_trips` `:311`, `tables_round_trip_across_row_groups`
`:328`, `try_load_or_empty_empties_only_a_missing_file` `:352`,
`call_target_assign_object_round_trips` `:386`,
`callee_info_dispatch_key_round_trips` `:429`, `callee_resolvents_round_trips`
`:482`, `taint_edge_flow_edge_round_trips` `:525`, `intent_pair_round_trips`
`:586`, `deep_tables_round_trip` (`facts.rs:2379`). **H / S** once C4/C5 exist.

**S5. Whole index save and load** (`ctadl-rs/ctadl-index/src/index_engine/mod.rs:174`
`IndexFacts::try_save`, `:233` `try_load`, `:803`/`:862` `IndexResult`;
`facts.rs:2209`/`:2221` `IdMap`). *Property:* round trip gives an index equal
by content (or by `index-canon` naming); a value saved under one intern order
and loaded under another compares equal. Generalizes
`output_does_not_depend_on_intern_order` (determinism.rs:295). **M / M.**

**S6. `source-info` encodings** (`ctadl-rs/source-info/src/serialize/leb128.rs:6`,
`:25`, `:49`, `:69`; table serializers `serialize/mod.rs:22`, `:37`,
`artifact.rs:14`, `file_span.rs:52`; `parquet_io.rs:277`
`write_parquet_source_info`, `:407` `read_parquet_source_info`). *Property:*
LEB128 round trip over all `u32`/`i32` with written length = read length;
table round trips, truncated input rejected; parquet round trip
(`parquet_io.rs` has no tests). *Subsumes:* `uleb128_roundtrip` `:103`,
`sleb128_roundtrip` `:113`. Also dex-reader's LEB128
(`ctadl-rs/readers/dex-reader/src/parse_utils.rs:51`, `:72`) and cil-reader's
compressed integers (`raw/cursor.rs`, `compressed_int_sign_case` `:157`,
`compressed_uint_forms` `:174`): same law, one generator. **M / S.**

**S7. `source-info` builder and decoding**
(`ctadl-rs/source-info/src/builder.rs:74` `span_for`; `decode.rs:25` `decode_source`;
`line_map.rs:12`; `offset_to_line.rs:17`; `validation.rs:9`). *Property:*
builder against its `BTreeMap` reference (exists, LCG); `decode_source` keeps
length and valid UTF-8 unchanged for any bytes; `offset_to_line_column`
monotone and equal to naive counting. *Subsumes:* the 20k-request tests
(`builder.rs:266` and neighbours), `decode.rs` tests `:67`–`:110`,
`offset_to_line.rs:36`, `:43`, `validation.rs:53`–`:73`. **M / S.**

**S8. LSM stores** (`ctadl-rs/lsm/src/disk.rs` `DiskLsmMultiMap`, `LsmDiskCodec`
`:19`; `ctadl-rs/lsm/src/ascent_provider.rs:282` `LsmTuple`, `:838` `LsmStore`,
`:889` `Layout`; `ctadl-rs/lsm/src/bloom.rs`). `MmapLsmMultiMap` is already
model-based (§1.2). *Property:* extend the `BTreeMap` model to
`DiskLsmMultiMap` and its codec; `LsmTuple` round trip for any column types
and layouts; `prefix_get`/`prefix_groups`/`scan` against a `BTreeSet`; bloom
filter has no false negatives. *Subsumes:* `disk.rs` tests `:770`–`:911`,
`round_trips` (`ascent_provider.rs:2529`), `layout_table` `:2273`,
`no_false_negatives_and_few_false_positives` (`bloom.rs:98`), and most
`mmap.rs` tests `:1755`–`:2025`. **M / S.**

---

## 4. IR, passes and graph algorithms (I)

**I1. Verifier as an oracle** (`ctadl-rs/ctadl-ir/src/cir/mod.rs:1700` `verify`, `:1767`;
`ctadl-rs/ctadl-ir/src/cir/verify.rs:235` `CirVerify`). Every import is verified on
save. *Property:* no panic on any decoded program; serial and parallel
verdicts agree (`verifies_in_parallel` `:1782`); every pass maps verified to
verified; generated ill-formed programs are rejected with the right error.
*Subsumes:* the `verify_rejects_*` tests (`cir/tests.rs:353`–`:589`) as
generated negative cases. **M / M.**

**I2. IR text printer** (`ctadl-rs/ctadl-ir/src/cir/mod.rs:2081` `Display for
Program`, `:1870` `FunctionData`). The equality oracle most IR tests rely on.
There is no CIR text parser, so no round trip; a parser would be L effort.
*Property:* deterministic; equal programs print equal text. *Subsumes:*
partly `test_display_uses_canonical_grammar` (`cir/tests.rs:224`). **L / S.**

**I3. IR containers** (`ctadl-rs/ctadl-ir/src/cir/sources.rs:20` `Sources`;
`ctadl-rs/ctadl-ir/src/index/index_vec_deque.rs:109` `push_front`, `:126` `insert_at`,
`:209` `drain_enumerated`, `:230` `truncate`; `index_vec.rs`, `slice.rs`).
*Property:* model-based against `Vec`/`VecDeque` over random op sequences,
enumerated indices consistent after `push_front`. The `index` module has no
tests. *Subsumes:* `push_collect_and_retain_agree_with_a_vec`
(`sources.rs:273`). **M / S.**

**I4. SSA construction** (`ctadl-rs/ctadl-ir/src/ssa/mod.rs:398` `transform_program`,
`:444` `transform`, `:494` `prune_unreachable_nodes`). *Property:* one
definition per version; each use dominated by its definition; phis exactly
at the pruned, live iterated dominance frontier; globals never versioned;
deterministic phi order; and semantically, `semantics::evaluate` observes
the same before and after. *Inputs:* random CFGs with statements (O1).
*Subsumes:* `test_ssa_function_f`/`g`/`g1`/`h` (`ssa/tests.rs:194`–`:228`),
`test_ssa_never_versions_a_global` `:239`, `test_prune_unreachable` `:271`,
`test_pruned_phis_are_the_live_minimal_phis` `:575`, `test_pruned_diamond`
`:593`, `test_pruned_loop` `:642`, `test_phi_order_deterministic` `:663`.
**H / M.**

**I5. IR passes** (`ctadl-rs/ctadl-ir/src/ssa/dead_temps/mod.rs:52`,
`coalesce/mod.rs:46`, `compose_loads/mod.rs:48`, `copy_prop/mod.rs:80`,
`mem2reg/mod.rs:295`; `Pipeline` `ssa/mod.rs:125`, `index_default` `:152`,
`run_pipeline_with_threads` `:289`). *Property:* semantics preserved (S18:
the SSA form's observable is unchanged, up to the declared register rows:
mem2reg may only lose, copy_prop only add); idempotent (second run changes
nothing); threaded = serial; verified in, verified out. This is
`passes_preserve_the_observable` (§1.4) on generated programs. *Subsumes:*
`test_pipeline_cleanups_are_noops_after_index_default` (`ssa/tests.rs:332`),
`test_pipeline_threads_match_serial` `:379`, `test_pipeline_none_is_identity`
`:402`; `second_run_changes_nothing` (`mem2reg/tests.rs:269`),
`full_second_run_changes_nothing` `:472`; `copy_cycle_terminates_and_deletes_both`
(`copy_prop/tests.rs:293`), `representatives_agree_with_resolve` `:307`,
`function_with_no_aliases_is_unchanged` `:398`, `empty_function_is_a_noop`
`:414`; `deletes_dead_temp_preserving_order_of_survivors`
(`dead_temps/tests.rs:262`), `empty_function_is_a_noop` `:327`;
`composed_chain_mentions_what_the_path_mentions` (`compose_loads/tests.rs:126`);
and many of the ~80 shape tests in the pass test files (21 dead_temps, 12
coalesce, 4 compose_loads, 23 copy_prop, 21 mem2reg). **H / M** given O1.

**I6. Graph algorithms** (`ctadl-rs/ctadl-ir/src/graph/mod.rs:347`
`find_annotated_paths_from_set`, `:429` `reachable`; `graph/sweep.rs:267`;
`graph/scc/mod.rs:84` `Sccs`; `graph/dominators/mod.rs:43`, `:69`;
`graph/sort/mod.rs:52`; `graph/csr.rs:10`). *Property:* model-based against
naive references: SCCs and their min/max annotations against mutual
reachability; dominators against the iterative set algorithm, frontiers
against the definition; topological order respects every edge or reports a
cycle iff there is one; sweep search = BFS, keeps `check_sweep`'s
invariants, independent of block numbering; every found flow path is a walk
of the graph. *Inputs:* random labeled digraphs (generalize
`tangled_graph`). *Subsumes:* the 15 scc tests (`scc/tests.rs:89`–`:423`),
4 dominator tests, 8 sort tests, `sweep_reaches_what_breadth_first_reaches`
(`graph/tests.rs:673`),
`find_annotated_paths_from_set_shares_visited_and_finds_all_targets` `:422`,
`one_block_is_discovery_order` `:656`, `from_edges_groups_successors_by_node`
(`csr.rs:63`). **M / S.**

**I7. Class hierarchy and method resolution**
(`ctadl-rs/ctadl-ir/src/cir/call.rs:627` `JavaMethodResolution::declaring_class`;
Python C3 MRO `ctadl-rs/frontends/ctadl-python/src/hierarchy.rs:571` `mro`, `:610`
`c3_merge`). *Property:* resolution against a brute-force walk of a random
class/interface DAG; MRO equal to CPython's `__mro__`, or Python refuses
exactly where `c3_merge` returns `None`. *Subsumes:* `call.rs` tests
`:1234`–`:1335` (6), `mro_is_c3_and_falls_back_to_depth_first`
(`hierarchy.rs:640`). **M / M.**

**I8. Codegen, CIR to index facts** (`ctadl-rs/ctadl-ascent/src/codegen/mod.rs:339`
`codegen_program`). *Property:* no panic on any verified SSA program; every
emitted access path normal; deterministic; invariant under renaming locals.
*Inputs:* O1. *Subsumes:* some of the 32 `codegen/tests.rs` tests. **M / M.**

---

## 5. Readers and binary formats (R)

All parse untrusted bytes; none is fuzzed today.

**R1. DEX parser** (`ctadl-rs/readers/dex-reader/src/parser.rs:82` `DexParser::new`,
`:1001` `parse_class_data`, `:1156` `parse_code_item`, `:1302`
`decode_code_item`; `debug_info.rs:24`; `basic_blocks.rs:165`). *Property:*
fuzz: no panic, no hang; every method decodes or gives a typed `DexError`.
*Inputs:* mutated `.dex` from the javac+dx samples and an APK's
`classes*.dex`. *Subsumes:* `a_goto_before_payload_padding_keeps_its_target`
(`basic_blocks.rs:440`), `string_data_item_is_bounded_by_its_terminator`,
`unterminated_string_data_item_is_out_of_bounds` (`parse_utils.rs:388`,
`:407`). **H / S.**

**R2. Modified UTF-8** (`ctadl-rs/readers/dex-reader/src/parse_utils.rs:122`,
`ctadl-rs/readers/jvm-reader/src/parse_utils.rs:79`). *Property:* round trip for any
UTF-16 sequence, unpaired surrogates included; the two readers agree byte
for byte; optionally against Java's `DataInputStream.readUTF`. *Inputs:*
random `u16` vectors. *Subsumes:* the 9 parallel tests in each crate,
`ascii_round_trips` … `truncated_sequences_are_rejected` (dex
`parse_utils.rs:233`–`:374`, jvm `parse_utils.rs:154`–`:293`). **M / S.**

**R3. JVM class and JAR parser** (`ctadl-rs/readers/jvm-reader/src/parser.rs:8`,
`jar.rs:39`, `flow.rs:240` `compute_basic_blocks_for_method`, `:530`
`normalize_stack_slots_for_method`). *Property:* fuzz: no panic on mutated
`.class`/`.jar`; stack errors typed. Generated: random valid classes (ASM)
judged by the existing `jvm:asm-flow`/`jvm:opcodes` oracles. *Subsumes:*
much of `flow.rs:2341`–`:2973` (per-opcode stack effects, e.g.
`sipush_reads_two_operand_bytes`, `multianewarray_consumes_one_slot_per_dimension`,
`a_stack_underflow_names_the_instruction` `:2944`). **H / M.**

**R4. JVM descriptors** (`ctadl-rs/readers/jvm-reader/src/flow.rs:908`, `:979`, `:992`,
`:1001`; `ParameterSlotMap::for_method` `:1028`; also
`ctadl-rs/frontends/ctadl-pcode/src/jni_registry.rs:1006` `descriptor_params`).
*Property:* slot count = sum of widths; `ordinal_for_slot` consistent;
descriptor round trip. *Inputs:* grammar-generated descriptors. *Subsumes:*
`parameter_slot_map_*` (`flow.rs:2740`–`:2783`), `test_descriptor_*` `:2341`,
`:2366`, `descriptors_are_validated_through_the_return_type`
(`jni_registry/tests.rs:279`). **L / S.**

**R5. APK, XAPK, ZIP and binary XML** (`ctadl-rs/readers/dex-reader/src/apk.rs:89`,
`:131`, `:160`, `:286`, `:381`, `:453`; `axml.rs:131` `parse_manifest`).
*Property:* fuzz: no panic; no entry name escapes the target directory;
file-based and byte-based listings agree. *Subsumes:*
`listing_from_a_file_matches_listing_from_bytes` (`apk.rs:706`),
`a_nested_or_traversing_entry_name_is_not_a_library` `:851`,
`object_file_magic_accepts_elf_and_mach_o_and_rejects_junk` `:863`,
`binary_xml_is_reported_clearly` (`axml.rs:500`). **M / S.**

**R6. ELF scanning for JNI** (`ctadl-rs/frontends/ctadl-pcode/src/jni_registry.rs:214`
`scan_import`, `:374` `elf_machine_class`, `:408` `ghidra_signatures`).
*Property:* fuzz: no panic on mutated ELF32/64. *Subsumes:*
`a_non_elf_file_is_a_quiet_no_op` (`jni_registry/tests.rs:302`), `elf64_*`,
`elf32_masks_the_thumb_bit` `:318`–`:414`. **M / S.**

**R7. Pcode fact tables** (`ctadl-rs/readers/pcode-reader/src/table.rs:79` `parse`,
`:101` `split_lines`; `lib.rs:325` `read_all_facts`). *Property:* for random
tables, chunk and window sizes, plain or gzip: equal to a one-shot CSV
parse; malformed rows give an error. *Subsumes:*
`a_big_table_parses_in_file_order` `:221`,
`a_table_reads_the_same_across_windows` `:236`, `chunks_end_at_line_ends`
`:270`, `quoted_fields_are_read_as_csv` `:207`. **M / S.**

**R8. Python bytecode text** (`ctadl-rs/readers/python-bytecode-reader/src/parse.rs:35`).
Already round-trip proptested (§1.2). *Property:* fuzz: arbitrary or mutated
text gives `Err`; differential against CPython `dis` on random Python
source, on every installed version (extends `differential_round_trip` from
4 snippets). *Subsumes:* `malformed_inputs_never_panic`
(`tests/extraction.rs:365`), `differential_round_trip` (`differential.rs:95`),
most of `extraction.rs:76`–`:321`. **H / S** (fuzz), **M** (random Python).

**R9. CIL image, metadata and PDB** (`ctadl-rs/readers/cil-reader/crates/cil-reader/src/model/module.rs:236`
`Module::read`; `raw/pe.rs:216`; `model/pdb.rs:101`;
`ctadl-rs/readers/cil-reader/crates/cil-dump/src/lib.rs:1055` `sweep`). *Property:*
fuzz: no panic, no hang (cycles, out-of-range indices, deep nesting are the
known bug classes, from `malformed.rs`). `sweep` already reads everything and
is a ready harness body. *Inputs:* mutated Cecil corpus and GapGen/PtrGen
outputs (`ctadl-rs/readers/cil-reader/tools/GapGen/Program.cs:1`). *Subsumes:* the 17
`malformed` ports, `overlong_blobs`, `guid_indexes_past_the_heap`
(`raw/heaps.rs:386`, `:405`), `section_end_wraps`, `file_offset_wraps`
(`raw/pe.rs:485`, `:494`), `a_deep_blob_is_an_error_not_a_stack_overflow`
(`model/sig.rs:601`). **H / S.**

**R10. CIL instruction decoding and method flow**
(`ctadl-rs/readers/cil-reader/crates/cil-reader/src/cil/decoder.rs:119`;
`flow/method.rs:343` `MethodFlow::build`; checkers `flow/check.rs:230`,
`:428`). *Property:* random IL byte streams: layer-1/layer-2 invariant
violations empty or recorded as `FlowWarning`; no panic. *Subsumes:*
`bytes_past_the_tables_are_errors` (`decoder.rs:267`),
`table_holes_read_as_nop_with_a_branch_operand` `:222`, the opcode tests in
`flow/opcode_tests.rs`. **H / S.**

**R11. CIL type names and signatures** (`model/typeparser.rs:58`
`ParsedType::parse`, `:73` `cecil_full_name`; `model/sig.rs:254`
`SigReader`). *Property:* parse∘print∘parse round trip; no panic on
arbitrary strings or blobs; nesting within the depth limit. *Subsumes:*
`typeparser.rs:480`–`:616` (10, incl. `deep_nesting_does_not_recurse`),
`nesting_*` (`sig.rs:587`–`:655`). **M / S.**

**R12. Reader against external tool on generated inputs.** The nightly
oracles (§1.4: baksmali, dexlib2, ART, javap, ASM, JVM, Cecil) run on fixed
corpora and single-opcode probes. *Property:* same oracles on random
instruction sequences and random methods (random smali, ASM-generated
classes, dnlib/GapGen-generated assemblies). **H / L.**

**R13. DEX reader against JVM reader** on the same Java source. *Property:*
same classes and methods, same per-method line maps, compatible call
targets. *Inputs:* random Java compiled by javac, then by d8/dx. Nothing
cross-checks them today. **M / M.**

**R14. Pcode reader against Ghidra or objdump** (`ctadl-rs/xtask/src/regression.rs:1813`
`run_pcode_facts`, `:1850` `check_pcode_facts`, one case today). *Property:*
exported function boundaries and facts agree with a second source. **L / L.**

---

## 6. Frontends and import (F)

The general properties, for every frontend: no crash on any input; output
always verifies (enforced on save, `ctadl-rs/ctadl-import/src/store.rs:51`); every
function or method in the input appears in the IR or in a notification
("import all the code you can"); a corrupt unit drops only itself; output
independent of file order, `-j` and hash seeds.

**F1. C frontend, tree-sitter** (`ctadl-rs/frontends/ctadl-c/src/lib.rs:1047`
`parse_c_program`, `:1058`, `:1076`). *Property:* the general ones (tree-sitter
accepts any bytes, so no panic is a real requirement); every
`function_definition` becomes a function; metamorphic: `a[N]` ≡ `*(a+N)`,
`p->f` ≡ `(*p).f` give the same flows. *Inputs:* Csmith or YARPGen, mutated
`nightly/tests/c`. *Subsumes:* many of the 295 lowering tests in
`frontends/ctadl-c/src/tests.rs` (e.g.
`nonconstant_subscript_may_alias_constant`,
`constant_pointer_offset_deref_is_a_subscript`). **H / M.**

**F2. C frontend against pcode frontend** on the same `.c`. Nightly already
runs both on each C program with no cross-check. *Property:* the flows of
the `C:` case ⊇ or ≈ those of the pcode case, up to documented differences.
*Inputs:* the same generated C as F1, compiled with gcc. **M / M.**

**F3. Lua** (`ctadl-rs/frontends/ctadl-lua/src/lib.rs:126` `import_lua`). *Property:*
the general ones; non-UTF-8 input; module-name spellings resolve to one name.
A real-`lua` dynamic oracle like Python's and PHP's does not exist yet and
would make O3 possible for Lua. *Inputs:* grammar-generated Lua, mutated
`nightly/tests/lua`. *Subsumes:* `a_file_that_is_not_utf8_still_parses`
(`lib.rs:4174`), `every_spelling_of_a_module_resolves_to_one_name` `:3967`.
**M / S.**

**F4. PHP** (`ctadl-rs/frontends/ctadl-php/src/lib.rs:186` `import_php`). *Property:*
the general ones; unhandled syntax counted, never fatal. *Inputs:*
grammar-generated or mutated PHP. *Subsumes:*
`regression_cases_lower_and_verify` (`tests.rs:12`),
`unhandled_syntax_is_counted_in_notifications` `:499`. **M / M.**

**F5. Python** (`ctadl-rs/frontends/ctadl-python/src/lib.rs:70` `import_python`).
*Property:* the general ones; every code object becomes a function;
deterministic over random hash seeds and across interpreter versions where
the bytecode means the same. *Inputs:* random Python source (e.g.
hypothesmith-style). *Subsumes:* `ir_does_not_depend_on_string_hash_seed`
(`tests/hash_seed.rs:21`, then on random programs),
`classes_bases_and_methods_on_3_10_and_3_12` (`tests/class_hierarchy.rs:146`),
`lowers_and_verifies` (`lib.rs:3608`). **H / M.**

**F6. JVM frontend** (`ctadl-rs/frontends/ctadl-jvm/src/lib.rs:80`, `:198`). *Property:*
an undecodable method loses only its body and is reported once. *Inputs:*
mutated classes (R3). *Subsumes:* `undecodable_method_is_imported_without_a_body`
(`tests.rs:90`), `undecodable_methods_of_a_jar_are_reported_once` `:139`,
`import_jar_of_*` `:605`–`:624`. **M / S.**

**F7. DEX frontend** (`ctadl-rs/frontends/ctadl-dex/src/lib.rs:198`, `:236`).
*Property:* a corrupt method or class drops only itself; every const opcode
lowers to the same value assignment. *Subsumes:*
`one_bad_method_drops_only_its_body`, `a_bad_class_is_left_out_and_the_rest_imports`,
`a_bad_method_in_one_dex_of_an_apk_keeps_the_others` (`tests.rs:1039`,
`:1065`, `:1157`), the `const*_assign` series `:77`–`:191`. **H / S.**

**F8. DEX and JVM frontends on the same Java.** The same 62 nightly configs
run through both with no cross-check. *Property:* equal method sets and
equal flows, up to documented differences. *Inputs:* random Java (R13).
**M / M.**

**F9. DEX merged-class splitting and keyed specialization**
(`ctadl-rs/frontends/ctadl-dex/src/merged.rs:1`, `keyed.rs:1`). *Property:*
metamorphic: specializing never loses a flow against the union lowering.
*Inputs:* R8-merged random Java/Kotlin lambdas. *Subsumes:*
`switch_takes_its_arm_or_falls_through` (`merged.rs:1035`),
`an_if_on_the_key_takes_one_way` (`keyed.rs:1237`),
`constant_key_calls_reach_specializations` (`tests.rs:1389`). **M / L.**

**F10. Pcode frontend** (`ctadl-rs/frontends/ctadl-pcode/src/lib.rs:133`
`lower_facts`). *Property:* random or mutated fact directories lower or give
typed errors; output verifies. *Subsumes:* parts of `lib.rs:2747`–`:3267`.
**M / M.**

**F11. CIL frontend** (`ctadl-rs/frontends/ctadl-cil/src/lib.rs:146`
`import_assembly`, `:444` `is_cli_image`). *Property:* `is_cli_image` agrees
with `Module::read` on mutated bytes; the `cil:frontend` sweep on fuzzed
assemblies. *Subsumes:* `is_cli_image_matches_whole_file_read`
(`tests.rs:180`), `columns_are_utf16_units` (`lines.rs:331`). **M / S.**

**F12. Language autodetection and mixed directories**
(`ctadl-rs/ctadl-ascent/src/main.rs:2199` `autodetect_import_language`, `:2271`
`file_looks_binary`; `ctadl-rs/ctadl-frontends/src/mixed.rs:31` `languages_in`).
*Property:* deterministic; `--language X` ≡ autodetection when it picks X;
random file trees never panic. *Subsumes:*
`a_directory_is_detected_by_the_languages_it_holds` (`main.rs:2576`),
`ctadl-rs/ctadl-ascent/tests/integration/mixed_directory.rs` (5). **M / S.**

**F13. Import scheduling budget** (`ctadl-rs/ctadl-frontends/src/budget.rs:63`
`Budget`, `:315` `run_ordered`). *Property:* grants never exceed the budget;
results come back in index order under random request mixes and thread
interleavings. *Subsumes:* `concurrent_grants_stay_within_the_budget`
`:393`, `every_result_is_reported_in_index_order` `:436`. **M / S.**

**F14. Import is idempotent.** *Property:* re-importing with `--force` gives an
identical index and identical query answers; importing a directory equals
importing its files separately where languages do not interact. *Inputs:*
any generated program. **M / S** once a program generator exists.

---

## 7. Flowy (W)

Flowy is the small test language that writes IR directly
(`ctadl-rs/docs/flowy.md`, grammar F2 at `docs/flowy.md:38`); it is the cheapest
route to generated IR programs with sources and sinks.

**W1. Flowy parser and checker** (`ctadl-rs/frontends/ctadl-flowy/src/parse.rs:172`
`peg::parser!`; `lib.rs:416` `compile_program_contents`; `check.rs:106`
`check_source`). *Property:* fuzz: arbitrary or mutated text gives located
errors, never a panic (panics have happened: see
`star_path_is_a_compile_error_not_a_panic`, `lib.rs:1437`); one error per
broken definition, the rest kept. *Subsumes:* that test,
`star_path_on_a_store_is_a_compile_error` `:1479`,
`collects_an_error_per_broken_def_and_keeps_the_rest` (`check.rs:466`).
**H / S.**

**W2. Generated well-formed flowy programs.** The generator behind O1 when
written as source rather than as IR: random programs from the F2 grammar
with `source`/`sink` calls, globals, calls, indirect calls and stores
through access paths. Feeds W1, I4, I5, E1–E5, O1, D7. *Subsumes:* turns the
22 semantics programs and 107 `.tnt` programs into seeds. **H / M.**

**W3. PEG parser against tree-sitter-flowy**
(`ctadl-rs/frontends/ctadl-flowy/tree-sitter-flowy/grammar.js`). *Property:* both
accept the same strings; flowy's access-path segments agree with the
canonical grammar (C2). *Subsumes:* `flowy_*_agree_with_the_canonical_grammar`,
`flowy_rejects_what_the_canonical_grammar_rejects` (`lib.rs:1306`, `:1398`,
`:1424`). **M / S.**

**W4. Flowy printing.** No IR-to-flowy printer exists. With one, parse∘print
round trips, and `Display` of `Endpoint`, `SummarySpec` and `Port`
(`lib.rs:64`, `:140`, `:221`) round trips through `parse_summary_ap` (`:887`).
It would also let O1 shrink failing IR programs into readable flowy.
**M / M.**

---

## 8. CLI (X)

`ctadl` subcommands (`ctadl-rs/ctadl-ascent/src/main.rs:30`–`:168`): import, index,
query, go, init-model, migrate-models, inspect, diff-index, diff-query,
report, check, stub-natives. 11 tests in `main.rs` (from `:2289`), 56 in
`ctadl-rs/ctadl-ascent/tests/integration/cli.rs`.

**X1. Option combinations do not crash.** *Property:* random combinations of
flags over small imports exit 0 or with a clean usage error, never a panic
or a hang. Options: `IndexArgs` `main.rs:583`–`:776`, `CallPolicyArgs`
`:511`–`:552`, `--lsm*` `:708`, `--prune-unreachable-cfg-nodes` and
`--alias-rule` `:660`, `--hybrid-context` and `--context-join` `:680`.
*Inputs:* random flag sets, small flowy and Lua programs. *Subsumes:*
`index_jobs_default_to_four` (`main.rs:2336`), `diff_index_parses`,
`diff_query_parses` `:2446`, `:2486`, `inspect_*` usage tests `:2417`–`:2563`,
`index_limits_flags_and_variable` (`cli.rs:1796`). **H / M.**

**X2. Options that must not change answers.** *Property:* differential, by
`diff-index` and `diff-query`: `-j N` ≡ `-j 1`; `--lsm` ≡ memory;
`--context-join` scan/sets/unfold equal; copy cycles on/off equal; explicit
default values ≡ omitted. The process-level form of E1/E2. **H / M.**

**X3. Options that must order answers.** *Property:* monotonicity: precision
settings (`--hybrid-context`, `--alias-rule`, `--mem2reg`, limits) only
shrink or grow the set of flows in the documented direction. The CLI form of
E3. **M / M.**

**X4. `go` against `import` + `index` + `query`.** *Property:* metamorphic:
same SARIF by `diff-query`, same index by `diff-index`. *Subsumes:*
`same_project_is_identical` (`cli.rs:1974`). **M / S.**

**X5. Value parsers** (`ctadl-rs/ctadl-ascent/src/main.rs:793` `parse_size`, `:782`
`parse_mem2reg`). *Property:* round trip with the printed form; scaling by
unit; no panic or silent saturation on huge numbers. *Subsumes:*
`sizes_parse` (`main.rs:2404`). **L / S.**

**X6. `check` and `migrate-models`** (`main.rs:155`, `:1767` `check_flowy`;
`main.rs:62`, `:1091`). *Property:* `check` exits 0 exactly when there is no
error diagnostic, on any text; `migrate-models` never panics on random JSON5
generators, its output always parses as Portcullis and migration is
deterministic (Q6). *Subsumes:* `check_takes_several_files` (`cli.rs:2991`),
much of `ctadl-rs/ctadl-ascent/tests/integration/json_error_handling.rs` (49).
**M / M.**

---

## 9. Index engine (E)

**E1. The four index engines agree** (dispatch
`ctadl-rs/ctadl-ascent/src/index_engine.rs:27` `taint_index_with_config`; engines
`ctadl-rs/ctadl-index/engines/serial/src/lib.rs:29`, `par/src/lib.rs:29`,
`lsm/src/lib.rs:21`, `lsm-par/src/lib.rs:21`; `Storage`, `Parallelism`
`ctadl-rs/ctadl-index/src/index_engine/mod.rs:583`, `:553`). *Property:*
differential: every output relation equal by content, for generated
programs; also repeated parallel runs, and tiny LSM memtable limits.
*Inputs:* O1/W2 programs through codegen, or generated `IndexFacts`.
*Subsumes:* `parallel_engine_matches_serial`
(`ctadl-rs/ctadl-ascent/src/index_engine_tests.rs:90`), `lsm_storage_matches_memory`
`:138`, `dumps_agree_across_engines` `:684`, part of
`a_memory_limit_stops_every_engine` `:642`, the storage loop in
`jni_summary.rs:313`. Today all on one C fixture. **H / M.**

**E2. Settings that must not change the fixpoint** (`ContextJoin`
`ctadl-rs/ctadl-index/src/index_engine/mod.rs:424`; copy cycles `IndexConfig` `:370`,
`copy_cycles.rs:72` `apply`, `:307` `restore`). *Property:* differential:
identical relations. *Subsumes:* `context_joins_agree`
(`index_engine_tests.rs:430`), `copy_cycles_preserve_the_index` `:526`,
`copy_cycles_collapse` (`copy_cycles.rs:504`). **H / S** once E1's inputs
exist.

**E3. Precision settings are ordered** (`HybridContext` `mod.rs:468`;
`alias_rule`; `deref_paths`). *Property:* monotonicity in the documented
order (Decision ⊑ Bounded(k) ⊑ Collapse, Bounded(k) ⊑ Spill(k), all ⊑ None;
`Bounded(1)` ≡ `Collapse`; refinement as k grows; `alias_rule` off ⊆ on;
`deref_paths` only adds). No test compares hybrid contexts today. **H / M.**

**E4. Index-engine invariants.** *Property:* determinism (shuffled fact rows
and different intern orders give the same result); monotonicity (adding
facts never removes rows); a run stopped by time or memory keeps a subset of
the fixpoint; the fixpoint interns nothing new. *Subsumes:*
`fixpoint_interns_nothing` (`index_engine_tests.rs:565`),
`a_timed_out_run_keeps_its_partial_store` (`cond_trie.rs:1720`); generalizes
determinism.rs:295. **M / M.**

**E5. Condition-lattice stores** (`ctadl-rs/ctadl-index/src/index_engine/cond_trie.rs:159`
`CondTrie`, `c_cond_trie.rs:166`, `locals_trie.rs:238`, `c_locals_trie.rs:293`,
`lsm_cond.rs`). *Property:* model-based against a plain Ascent `lattice` (as
the LCG test already does), plus views agree with rows and absorb is union,
now with shrinking. *Subsumes:* `cond_trie.rs:1678`, `:1720`, `:1815`;
`c_cond_trie.rs:1347`; `views_agree_with_their_rows` (`locals_trie.rs:1248`),
`absorb_unions_the_stores` `:1270`; `c_locals_trie.rs:1534`, `:1556`.
`concurrent_inserts_have_exactly_one_winner` `:1598` stays. **H / S.**

**E6. Hash sets and groups** (`ctadl-rs/ctadl-index/src/index_engine/hybrid_set.rs:112`
`HybridSet`, `hybrid_set/raw.rs:177` `RawTable`, `swiss.rs`;
`path_group.rs:43` `PathGroup`). *Property:* model-based against `HashSet`
over insert, contains, merge (count of new elements) and reserve, across the
small/large threshold both ways; drop counts; adversarial hashes. *Subsumes:*
`matches_a_set_model_across_the_threshold` `:404`,
`matches_a_set_model_with_no_small_regime` `:433`,
`absent_elements_are_not_found_at_every_size` `:451`,
`merge_is_a_union_and_reports_new_elements` `:481`,
`drops_each_element_exactly_once` `:641`, `transition_preserves_contents`
`:725`, `other_thresholds_switch_at_their_own_boundary` `:745`,
`group_scans_agree_with_a_byte_loop` (`swiss.rs:291`); `regimes_agree`
(`path_group.rs:536`), `merge_counts_new_leaves` `:597`,
`agrees_with_a_set_model` `:640`. **M / S.**

**E7. `PathSet`, the admissible access paths**
(`ctadl-rs/ctadl-index/src/index_engine/path_set.rs:138`, `from_paths` `:163`,
`splits` `:284`, `concat` `:352`, `substitute_prefix` `:430`). *Property:*
model-based on random member sets: `concat` answers "is the concatenation a
member" and builds it; `splits` = all prefix/suffix pairs of members.
*Subsumes:* `concat_matches_from_accesses` `:473`,
`concat_agrees_with_building_the_path` `:527`,
`substitute_prefix_agrees_with_path` `:588`, `value_absorbs_itself` `:612`,
`value_absorbs_offsets` `:627`, `splits_are_precomputed_per_member` `:640`,
`compute_paths_closes_under_terminal_value` (`mod.rs:3789`). **H / S.**

---

## 10. Query engine and Portcullis (Q)

**Q1. Query answering** (`ctadl-rs/ctadl-ascent/src/query_engine/mod.rs:152`
`taint_analysis`; `search.rs:161` `answer_query`, `:338` `reach_projection`;
`answer.rs:326`; `compact.rs:198` `CompactNode`, `:663` `CompactGraph`).
*Property:* every reported flow path runs from a selected source to a
selected sink along graph edges; the `each→each` units equal the reach table
restricted to the endpoints; `any→any` non-empty iff `each→each` is; each
unit reported once; answers independent of endpoint and row order; more
assign facts never remove a reached pair; a sanitizer never adds a flow
path; `CompactNode` keys round trip. *Inputs:* random query graphs, or facts
from generated programs. *Subsumes:*
`the_answer_does_not_depend_on_endpoint_order` (`answer.rs:1558`),
`each_form_answers_its_table` `:777`, `each_absorbing_form_answers_its_table`
`:1497`, `each_form_answers_its_table_with_a_sanitizer` `:1888`;
`each_each_is_the_reach_table` (`query_contract.rs:1706`),
`every_form_follows_from_the_table` `:1764`,
`sanitizers_do_not_change_a_run_without_sites` `:1224`;
`a_state_key_round_trips` (`compact.rs:1818`),
`compact_numbers_every_key_a_search_reaches` `:1907`. **H / M.**

**Q2. Portcullis parser** (`ctadl-rs/ctadl-ascent/src/models/portcullis/parse.rs:25`
`parse_program`, the PEG at `:187`; `ast.rs:24` `Span::line_col`, `:121`
`Query::canonical_text`; `relations.rs:103`/`:115` `SiteId`). *Property:*
fuzz: `Ok` or `Err` with a span in range; `canonical_text` re-parses to an
equal query and is idempotent; `SiteId` round trip. A whole-program round
trip needs an AST printer (M). *Inputs:* arbitrary text, grammar-generated
programs, mutated `models/defaults` and `nightly/**/*.ctadl`. *Subsumes:*
`a_query_has_one_canonical_text` (`portcullis/tests.rs:180`),
`a_malformed_query_is_named` `:233`, `parses_ports_and_paths` `:464`,
`port_paths_are_normalized` `:694`, `comments_are_skipped` `:602`,
`an_out_of_range_integer_literal_is_an_error` `:630`. **M / S.**

**Q3. Portcullis checker and planner** (`check.rs:391` `plan_rule`, `:1614`
`attribute_type`). *Property:* in every accepted rule's plan, head variables
are bound and filters run once their variables are bound; rejected rules give
named errors, never a panic; the plan's result does not depend on body-atom
order. *Subsumes (partly):* `head_variables_must_be_bound`
(`portcullis/tests.rs:723`), `a_negated_atom_needs_its_variables_bound` `:816`,
`a_body_splits_into_components_on_shared_variables` `:870`,
`the_planner_runs_filters_as_soon_as_they_are_bound` `:883`,
`components_keep_only_head_variables` `:941`. **M / M.**

**Q4. Portcullis evaluator** (`eval.rs:301` `evaluate_rule`, `emit.rs:190`
`RuleEmitter`, `mod.rs:605` `PortcullisMatcher`, `:716` `finish`;
`relations.rs:191` `ProgramFacts`). *Property:* model-based: equal to a naive
nested-loop join over the materialized relations, for random small
relations and random rules; metamorphic: body-atom order, import order
(bridging rules) and mode-priority resolution do not change the result;
building only the needed tables changes nothing. *Subsumes:*
`a_bridging_rule_fires_across_imports_in_either_order`
(`ctadl-rs/ctadl-ascent/tests/portcullis.rs:1732`),
`the_highest_priority_mode_wins_in_either_order` `:2016`,
`a_head_fires_once_per_distinct_binding_of_its_own_variables` `:554`,
`groundings_are_projected_onto_head_variables` `:1924`,
`a_repeated_variable_unifies_within_one_atom` `:1850`,
`only_the_needed_tables_are_built` `:1537`,
`an_attribute_test_and_a_test_of_its_variable_agree` `:363`. **H / M.**

**Q5. Answers are monotone in models.** *Property:* adding a source or sink
rule never removes an `each→each` flow; adding a propagation never removes
reach; adding a sanitizer only removes flows. *Inputs:* the shipped
`models/defaults` plus generated rules, over generated programs. **M / L.**

**Q6. JSON-to-Portcullis migrator** (`ctadl-rs/ctadl-ascent/src/models/portcullis/migrate.rs:78`
`migrate_generators`, `:1658` `quote`, `:1501` `segment_text`). *Property:*
`quote`d text parses back to the same string; every migration parses;
deterministic; no panic on random JSON5 generators. The golden differential
(`migration_equivalence.rs`, 11 tests) stays as the faithfulness oracle.
**L / S.**

---

## 11. Output, SARIF and diff tools (D)

**D1. SARIF writer** (`ctadl-rs/ctadl-ascent/src/query_engine/formatter.rs:1725`
`format_sarif`, `:1747` `format_model_check_sarif`;
`ctadl-rs/ctadl-import/src/sarif.rs:169` `document`). *Property:* valid SARIF 2.1.0
(the `checksarif` oracle) on every output, not only nightly cases;
deterministic and independent of intern and row order; every code-flow step
carries `taintVertex`, every non-endpoint step `callee` or `summarized`
(`step_props.rs` already has the checker, `check_rejects_a_bad_step` `:210`);
result count = answer count. *Inputs:* Q1 results, or generated programs.
*Subsumes (partly):* `site_callees_*` (`formatter.rs:3829`–`:3884`),
`ctadl-rs/ctadl-ascent/tests/integration/step_props.rs` (12). **M / M.**

**D2. `diff-index`** (`ctadl-rs/ctadl-index-diff/src/driver.rs:44`; `insn.rs`;
`table.rs:501`). *Property:* diff(x, x) identical; diff(b, a) is the mirror of
diff(a, b); invariant under shuffled rows, renumbered function, instruction,
span and import ids, re-split row groups; counts agree with DuckDB on random
indexes (today only on consecutive nightly indexes); JSON and text agree.
*Inputs:* random tables from the schema, or mutations of real indexes.
*Subsumes:* `every_table_shuffled_is_identical`, `swap_is_mirror`,
`output_is_deterministic`, `samples_independent_of_load_order`,
`json_matches_text`, `renumbered_functions_keep_names`,
`multiplicity_is_reported` (`ctadl-index-diff/src/tests.rs:565`, `:890`,
`:901`, `:914`, `:988`, `:431`, `:597`), `diff_index.rs` (7),
`same_project_is_identical` (`cli.rs:1974`). **H / M.**

**D3. `diff-query` and the SARIF reader**
(`ctadl-rs/ctadl-query-diff/src/driver.rs:85`; `parse.rs:149` `read_runs`).
*Property:* diff(x, x) empty; swap is mirror; invariant under permuting
unordered SARIF collections, renumbering logical locations and changing
message text (proved for the canonical form, not for this parser); default
mode ⊆ `--strict`; exit code independent of `--limit` and `--json`; fuzz:
malformed SARIF gives exit 2, never a panic. *Inputs:* schema-driven random
SARIF, mutations of real `ctadl query` output. *Subsumes:* `identical_self`,
`reordered_and_renumbered_is_identical`, `swap_is_mirror`,
`connections_swap_is_mirror`, `output_is_deterministic`, `json_matches_text`,
`errors_are_errors` (`ctadl-query-diff/src/tests.rs:273`, `:283`, `:449`,
`:1804`, `:481`, `:573`, `:824`), `bad_inputs_error` (`parse.rs:1599`),
`diff_query.rs` (20), `diff_query_malformed_exit_2`,
`diff_query_exit_independent_of_limit_and_json` (`cli.rs:2279`, `:2335`).
**H / M.**

**D4. Verified crates, compiled code** (`sarif-canon`: `canon.rs`, `sort.rs`,
`prims.rs`, `label_pairs.rs`, `u32_atoms.rs`; `multiset-diff`
`ctadl-rs/multiset-diff/src/lib.rs:266`; `index-canon` `ctadl-rs/index-canon/src/lib.rs:1139`
`Names::build`, `:1247` `name`). *Property:* the Verus theorems re-checked
as properties of the cargo build (canonical form invariant under permutation
and renumbering; diff empty iff equal; swap; counts; names equal a naive
group-and-rank model; unsorted input refused), as a guard against Verus and
cargo builds diverging and as a per-PR check between nightlies. *Subsumes:*
`sort_by_matches_std` (`prims.rs:864`), `canon_bag_sorts_and_keeps_duplicates`
`:877`, `product_sorted_deduped` (`label_pairs.rs:376`),
`sorted_by_cmp_result_u32` (`u32_atoms.rs:252`),
`cmp_result_matches_derived_ord` (`order.rs:2064`), `fixed_examples`
(`multiset-diff/src/lib.rs:411`), `fixed_example`, `unsorted_rows_are_refused`
(`index-canon/src/lib.rs:1445`, `:1465`). **M / S.**

**D5. Relation dumps** (`ctadl-rs/ctadl-index/src/index_engine/dump.rs:284`
`push_escaped`, `:302` `RelationDump`). *Property:* escaping injective;
output independent of intern ids. **L / S.**

**D6. Graphviz** (`ctadl-rs/ctadl-ascent/src/graphviz.rs`). *Property:* node ids
injective over distinct labels; node and edge counts equal the deduplicated
graph. *Subsumes:* `node_ids_survive_labels_that_differ_only_in_punctuation`
`:482`, tests `:384`–`:431`. **L / S.**

**D7. Report and stats** (`ctadl-rs/ctadl-ascent/src/stats.rs:6` `median`, `:65`
`percentile`; `ctadl-rs/diff-report/src/lib.rs:87` `write_samples`; `ctadl report`).
*Property:* weighted percentile = percentile of the expanded sample;
`smallest` keeps the first `limit` in order, shown + remainder = total;
report census invariants (`apk:report-invariants`) on generated programs.
*Subsumes:* `percentile_matches_the_expanded_sample` (`stats.rs:177`),
`test_median` `:163`, `smallest_keeps_first_limit`, `smallest_limit_zero`,
`write_samples_layout` (`diff-report/src/lib.rs:122`, `:137`, `:149`). **L / S.**

---

## 12. End-to-end oracles (O)

**O1. IR semantics against the analyzer on generated flowy programs.** The
reference implementation `ctadl_ir::semantics`
(`ctadl-rs/ctadl-ir/src/semantics/mod.rs:186` `evaluate`, `:193` `evaluate_programs`,
`:164` `ssa_form`; `Config` `:84`, `Ports` `:102`, `Seed` `:116`, `Observer`
`:124`, `Outcome` `:152`) computes the least labeling closed under rules
S1–S17 of `ctadl-rs/docs/ir.md`: calls unfolded as fresh instances, indirect calls
resolved by target labels, globals shared by name across programs, bounded
by `Config.path_bound` (6) and `Config.depth` (5); `Outcome` holds the
observations (function, sink site, label), unresolved calls and whether a
bound truncated it. The analyzer's side is `engine_observable`
(`ctadl-rs/ctadl-ascent/src/codegen/flowy.rs:461`): codegen, index engine, query
engine `reach_projection`. *Property:* on a generated program, when not
truncated: soundness (every reference observation is reported, except the
"loses" rows of the approximations register), and precision where meant to
be exact (every reported observation is a reference one, except the "adds"
rows). A weaker form needs no register: generate only programs without the
constructs the register rows name, and require equality. *Inputs:* W2
(flowy) or a direct CIR generator, with seeds, observers or source/sink
callees. *Subsumes or extends:* `engines_match_the_reference_up_to_the_register`
(`reference_parity.rs:152`), `passes_preserve_the_observable` (`passes.rs:166`),
`corpus_matches_the_semantics` (`semantics.rs:18`), the 10
`ctadl-ir/src/semantics/tests.rs` tests (e.g.
`store_through_a_copy_reaches_the_original` `:117`, `calls_are_instances`
`:191`, `two_programs_share_a_global_by_name` `:356`), and many flow-shape
tests in `index_engine_tests.rs` (e.g.
`a_store_through_a_copy_of_a_global_reaches_the_global` `:1311`) and in the
frontend test files once they reduce to IR. Expect most work in triage:
deciding whether a difference is a register row, a reference bug or an
analyzer bug. **H / L.** The highest-value entry in the inventory.

**O2. Properties of the semantics itself.** *Property:* monotone (more seeds,
larger bounds give more observations); independent of function and program
order; `evaluate_programs([p])` = `evaluate(p)`; invariant under renaming
locals. Needed so O1's oracle can be trusted. *Inputs:* O1's generator.
**M / S** given O1.

**O3. Dynamic oracles on generated source programs.** The Python and PHP
oracles (`ctadl-rs/xtask/src/oracle/`) run a program for real and record the flows
that reach sinks; today on the nightly cases only. *Property:* on random
Python or PHP programs with `source`/`sink`, ctadl reports every flow the run
shows (soundness against executions); a Lua oracle (real `lua`) would add
Lua. *Inputs:* grammar-generated programs with taint calls. **H / L.**

**O4. Bytecode-level dynamic oracles on generated methods.** `cil:exec` and
`cil:taint` (§1.3) already compare summaries with executions under random
arguments, on fixed methods. *Property:* the same on random methods; and
the same idea for DEX (ART) and JVM, which have per-opcode oracles but no
whole-method execution oracle. **H / L.**

**O5. Cross-frontend agreement on one program.** F2 (C vs pcode), F8 (DEX vs
JVM), R13; and across Python versions (F5). *Property:* the same flows up to
documented differences. **M / M.**

**O6. Against an older ctadl.** `ctadl-vs-baseline.sh` (§1.4) runs every
nightly query on two builds. *Property:* on generated programs, a change
meant not to change answers changes none (`diff-index`, `diff-query`); a
change meant to add precision only removes flows. Usable as a `cargo test`
over two binaries. **M / S.**

---

## 13. Regression harness (H)

**H1. Case discovery** (`ctadl-rs/xtask/src/discovery.rs`). *Property:* every config
has exactly one query among the files loaded with it; random file trees pair
consistently. *Subsumes:* `a_case_config_needs_a_sibling_model_file`,
`a_bridge_model_beside_a_jni_case_yields_an_ab_pair`, `kebab`
(`discovery.rs:761`, `:840`, `:1055`). **L / S.**

**H2. Verdicts** (`ctadl-rs/xtask/src/assertions.rs`;
`ctadl-rs/xtask/src/regression.rs:1283` `check_flow_case`; `oracle::compare` in
`ctadl-rs/xtask/src/oracle/mod.rs`). *Property:* monotone: reporting more flows
never turns a pass into a miss. *Subsumes:* `verdicts`
(`oracle/mod.rs:419`), `first_bad_labels_*` (`assertions.rs:1021`–`:1136`).
**L / S.**

**H3. Shared harness infrastructure.** Not an entry to test but one to build:
one seeded generator library (replacing the seven copied LCGs), proptest or
an equivalent with shrinking and saved regression seeds, cargo-fuzz targets
for every reader and parser, and long-run modes (many cases, nightly) as the
tracking ticket wants.

---

## 14. Recommendation

Entries per layer: core datatypes 11, store and encodings 8, IR 8, readers
14, frontends 14, flowy 4, CLI 6, index engine 7, query engine 6, output and
diff tools 7, end-to-end 6, regression harness 3: 94 in all.

Start in two places at once, because they share nothing and unblock
everything else:

1. **Small, high-value, no generator of programs needed:** the access-path
   family (C1, C2, C4), the lattice laws (C7), the store round trips (S3,
   S4) and the index engine's sets (E5, E6, E7). They are S effort, turn the
   existing LCG tests into shrinking properties, and replace about 80 unit
   tests. With them, fuzz targets for the parsers of untrusted bytes, which
   are the likeliest to crash today and are each a few lines once a harness
   exists: R9 (`cil-dump sweep` is already the body), R1, R8, W1, Q2, S1's
   decode, D3's SARIF reader.
2. **The program generator (W2, or a CIR generator) and O1.** It is the
   largest piece and the one the user named; it also unlocks I4, I5, E1–E4,
   X1–X4, D1 and O6, which together replace the bulk of the IR and
   index-engine unit tests. Start it as W2 feeding the three existing corpus
   oracles (`semantics.rs`, `passes.rs`, `reference_parity.rs`) unchanged,
   then widen what the generator produces.

Leave the source-language generators (F1, F5, O3, O4, R12) for after: they
need external toolchains and the most triage.
