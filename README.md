<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/readme/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="./assets/readme/hero-light.svg">
    <img src="./assets/readme/hero-light.svg" width="100%" alt="cubrid-dev2-btree-radix-sort-lean-verification: Lean 4 formal proofs and counterexamples for the CUBRID B-tree radix sort design">
  </picture>
</p>

<p align="center"><strong>English</strong> · <a href="./README.ko.md">한국어</a></p>

This repository verifies the CUBRID B-tree index build radix sort design (`radix.html`) in Lean 4. **Verdict: the core MSD sorting structure is conditionally sound, while the full HTML design is not verified as written.** One memory-ratio claim has a proved counterexample, and three implementation rules that affect sort order need explicit specification.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/readme/how-it-works-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="./assets/readme/how-it-works-light.svg">
    <img src="./assets/readme/how-it-works-light.svg" width="100%" alt="Architecture diagram showing radix.html feeding six Lean 4 modules under Radix/, checked by verify.sh, lake build, Main.lean executable tests, and ProofAudit.lean axiom audit">
  </picture>
</p>

The design rules in `radix.html` are modeled across six Lean 4 modules (`Domain`, `Encoding`, `Memory`, `Core`, `Protocol`, and `Counterexamples`) using only Lean 4.24.0 and `Std`. Running `./verify.sh` first rejects `sorry`, `admit`, `native_decide`, `axiom`, and `unsafe`, then runs `lake build` for kernel proof checking, executes `Main.lean` (`radix_checks`) for 28 regression checks, and audits 49 theorem axiom dependencies via `ProofAudit.lean` to confirm no `sorryAx` dependency exists.

## Quickstart

Requires Lean 4.24.0 (`lean-toolchain`). Mathlib and external packages are not used.

```bash
export PATH="$HOME/.elan/bin:$PATH"
./verify.sh
```

Run each stage individually:

```bash
lake build
lake exe radix_checks
lake env lean ProofAudit.lean
```

Latest verified run (2026-10-15): full `lake build` succeeded, **28** executable checks passed, **49** audited theorems showed only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorryAx`, `bash -n verify.sh` passed, and the SHA-256 of `radix.html` matched.

## Modules and key theorems

In `radix.html`, "reject -> compare sort" is a fallback for unsupported domains, not a decision to disable radix sort overall. Sections §2.5 and §8 route inputs as follows:

| Input / setting | Handling |
|---|---|
| `index_sort_method = compare` | Compare sort |
| `auto` or `radix` with a supported single-key domain | Radix sort |
| Unsupported single-key domain | Compare sort |
| Composite key unsupported from column 0 | Compare sort for the full run |
| Composite key with supported prefix, then unsupported column or >64 cumulative words | Radix sort on prefix; comparator on remaining suffix inside equal-prefix groups |

The counterexamples below do not force unsupported domains through radix sort. They isolate failures that occur when ambiguous rules are implemented in specific ways on allowed inputs. `radix.html` is kept unmodified.

| File | Design section | Proof or explicit boundary |
|---|---|---|
| [Core.lean](Radix/Core.lean) | §3, §5, §6: 256-bucket MSD, cutoff, insertion sort, OID/suffix finish | Permutation and sortedness for arbitrary finite inputs and cutoff |
| [Core.lean](Radix/Core.lean) | §5.1, §9.4: full-comparator monotone shortcut, arrival order | Shortcut safety; exact match with comparison sort and arrival independence under antisymmetric comparator |
| [Encoding.lean](Radix/Encoding.lean) | §7: signed transform, DESC complement, big-endian word, IEEE zero, OID reorder | General proofs for signed, complement reversal, 2-byte word, and OID volume/page/slot order; concrete proofs for IEEE ±0 and sample values |
| [Encoding.lean](Radix/Encoding.lean) | §8: column order, per-column ASC/DESC, NULL, final OID | Semantic sort correctness over concatenated fixed-length byte sequences and NULL tags |
| [Memory.lean](Radix/Memory.lean) | §4: record alignment, slot/word reservation, capacity, stack bound | Capacity preservation across accept/reset; stack formula from size and depth bounds; counterexample to 0.62% claim |
| [Protocol.lean](Radix/Protocol.lean) | §2: init/reserve/accept/sort/next/reset | Count/capacity and output conservation invariants; sortedness and record preservation after draining |
| [Domain.lean](Radix/Domain.lean) | §2.5, §7.2, §7.4, §8.2: family length/rejection, 64-word prefix | Executable domain plan; general proof that composite prefix words stay within budget |
| [Counterexamples.lean](Radix/Counterexamples.lean) | Ambiguous implementation rules | Kernel-checked theorems showing failing inputs exist |
| [Main.lean](Main.lean) | Selected §9 boundary inputs | Runtime comparison against merge sort |

Key theorems:

- `msd_perm`: no record is lost or duplicated; existing duplicates keep their exact count.
- `msd_sorted`: output is sorted by encoded byte order followed by the tie comparator.
- `msd_correct_for_comparator`: output is sorted by the real comparator **when encoding matches that comparator**.
- `msd_eq_comparisonSort`, `msd_arrival_independent`: exact match with comparison sort and independence from arrival order when the comparator distinguishes input records.
- `leBy_append`: splitting comparison at word or column boundaries equals comparing concatenated digits, including unsupported-suffix comparator fallback.
- `skip_constant_byte`, `equal_digits_use_tie`: skipping constant bytes and falling back to OID/suffix after exhausting key bytes preserve order.

In this model, `collect` concatenates stable bucket filters in byte order. That is the **semantic specification** a histogram -> prefix-sum -> stable-scatter implementation must satisfy, not a proof of C/C++ array scatter code.

## Findings and required spec clarifications

| Spec section | Verdict | Required fix or clarification |
|---|---|---|
| §4.3: stack is at most 0.62% of buffer | Counterexample to formula | Count bytes including the extra root entry. Fixed-ratio claims require explicit preconditions such as minimum buffer size. |
| §7.1 DESC complement + §6.2 DESC comparison reversal | Mis-sorts if both apply to the same encoded word | Encoded words are already transformed for requested direction, so compare unsigned ascending. OID always sorts ascending. |
| §5.1: stop if monotone after first word | Mis-sorts if checking only first word or key; safe with full comparator | Compare remaining key and OID when first words tie. When reversing a descending run, verify full reverse order including OID. |
| §7.1 fixed domain length vs. §7.2 VARBIT "round value bytes to 8 + 8" | Mis-sorts if count word offset varies per value | Fix data region length and count word offset to domain maximum bytes. Update §7.2 wording if §7.1 behavior is intended. |

1. **0.62% counterexample.** With a 4,096-byte buffer, 56-byte context, 40-byte minimum record footprint, max 100 records, and 8-byte key, stack entries equal `1 + min(255 * 8, 100 / 65) = 2`. Total usage fits (`56 + 32 + 100 * 40 = 4,088` bytes), yet reserved stack is `32 / 4,096 * 100 = 0.78125%`. `stack_percentage_counterexample` proves this arithmetic. The unconditional upper bound is `stack_bytes <= 16 + 16 * floor(N / 65)`. Whether small buffers are rejected by product settings is separate; the spec derivation omits that precondition.
2. **DESC double reversal.** Complementing bytes `1` and `2` produces `254` and `253`. Unsigned ascending order yields DESC `[2, 1]`; reversing comparison direction too flips it back to `[1, 2]`. `descending_double_reversal` refutes combining both rules. This is not a claim of a bug if actual code paths keep the two steps disjoint.
3. **Shortcuts skipping suffix or OID.** Two records with equal first word and suffixes `9, 2` look sorted on the first word while the full key is reversed. Equal keys with OIDs `[2, 1]` cannot terminate from a key-only check. Reversing keys `[2, 2, 1]` whose first two OIDs are `[1, 2]` flips equal-key OIDs to `[2, 1]`. These are proved in `first_word_shortcut_unsound`, `key_only_shortcut_unsound`, and `reverse_equal_keys_unsound`. The model's safe shortcut checks the full comparator and is proved separately from MSD core.
4. **Moving VARBIT count word.** For a domain allowing up to 9 bytes, compare `short = [0x01]` and `long = [0x01, 0, 0, 0, 0, 0, 0, 0, 0]`. Rounding per value places count `1` in word 2 of `short` and data `0` in word 2 of `long`, putting `long` first. Fixing both data regions to 16 domain bytes before the count word puts `short` first. `moving_count_word_unsound` proves both outcomes, and `planDomain` adopts the fixed-offset rule.

Storing VARBIT count in bytes rather than bits was not flagged as an issue. In local CUBRID revision `4adcd409072b189f5d965bde5750c53176d90de0`, `mr_data_cmpdisk_varbit` near `src/object/object_primitive.c:14031` converts bit length to byte length for `varbit_compare`, and `src/query/string_opfunc.c:8672` compares common bytes followed by byte length. That is an auxiliary source check, not a Lean proof linking those C++ functions.

## Proof scope and open obligations

`pending_mass_bound` proves `pending <= floor(N/65)` assuming every pending range has at least 65 records and ranges are disjoint with total size `<= N`. `pending_depth_bound` proves the depth bound assuming DFS stores at most 255 siblings per byte depth. `stackEntries_sufficient` combines both. Showing that a mutable stack preserves these invariants is a separate refinement obligation.

The spec formula defining max records in terms of "space below stack" is circular without an explicit evaluation order. The model supplies a conservative non-circular alternative `(buffer - context) / min_footprint` and proves it never under-reserves stack space for the resulting record count. Implementations must still verify whether `min_footprint` is a valid lower bound for every storage format and define behavior when `init` lacks space.

What is **not** proved here:

- Order agreement between actual CUBRID type encoders and comparators (collation tables, trailing-space settings, fixed/floating NUMERIC normalization and disk format, IEEE NaN policy, full IEEE real-number order).
- Precision-to-magnitude byte-length boundaries for `fixedNumeric` (explicitly passed into the model because `radix.html` lists only candidate sizes).
- Actual MIDXKEY NULL bitmap decoding, offset-255 sentinel, `key_off`, and host-endian decoding (the model receives pre-decoded columns; NULL pre-partitioning is modeled via tag order).
- Refinement from immutable list/byte functions to mutable home/spare arrays, synchronized slot/word moves, histogram/prefix-sum indexing, lazy word-cache reload, OR/AND varying-byte masks, and iterative DFS execution.
- Thread stack usage, absence of dynamic allocation, 32-bit overflow, `std::sort` implementation and performance, parallel worker consistency, and temp file/merge/leaf build integration. Lean's own executable allocates lists and is not allocation-free.

Do not cite this repository as a full proof of CUBRID's implementation or every requirement in `radix.html`. It establishes **conditional soundness of the core sort and pinpoints spec gaps**.

## Test inputs, source, and license

Executable regression checks cover run sizes `0, 1, 2, 63, 64, 65, 130, 512`, ASC/DESC/NULL combinations and reversed arrival order, equal keys with shuffled OIDs, a 17-byte common prefix, unsupported-suffix fallback, the 64-word boundary, rejection boundaries, and record overflow. Concrete runtime checks and universal Lean proofs are tracked as separate evidence.

- Source spec: [radix.html](radix.html) (SHA-256 `a5d2a8f743c0527f901365801b399c993b963f83a63e1ca0edb2a10419322e08`).
- Build outputs under `.lake/` are ignored; tracked under work-tracker **377**.
- License: no `LICENSE` file is present in this repository.
