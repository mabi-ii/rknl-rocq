# Verification log — RKNL complexity analysis in Coq/Rocq

Paper: M. Biernacka, W. Charatonik, T. Drab, *A Simple and Efficient
Implementation of Strong Call by Need by an Abstract Machine*, PACMPL
6(ICFP), 2022, article 94.

Scope of this session: **the complexity analysis (Section 5.4)**, i.e.
Table 6 (potential), Lemma 5.11 (decrease), Lemma 5.12 (increase),
Theorem 5.13 (bilinear bound), plus the parts of Lemma 5.14 that follow
from it (no silent loops, no stuck states) and a machine-checked
reproduction of Tables 2 and 3.  Soundness/completeness with respect to
normal order (Sections 5.1–5.3, 5.5) and the KL correspondence (5.6) are
not formalized; see §7.

Environment: Coq 8.18.0 (Ubuntu 24.04 package).  Rocq 9 is not in the
distribution archive; the sources use no `Coq.`/`Stdlib.` prefixes and no
version-specific features, so they are expected to build unchanged with
`rocq makefile` (see `Makefile`).  Every theorem is closed under the global
context (`Print Assumptions` reports no axioms); there are no `Admitted`.

---

## 1. Summary

| Paper | Coq | Status |
|---|---|---|
| Table 1 (RKNL) | `RKNL/Machine.v`: `step : rule -> conf -> conf -> Prop` | done, with two documented refinements (§3.1, §3.4) |
| "both machines are deterministic" (§5.6) | `step_rule_det` | done (rule choice unique) |
| Table 6 (potential) | `RKNL/Complexity.v`: `Φt Φv Φs Φσ Φk` | done, `Φσ` sums over all allocated locations (§3.4) |
| Lemma 5.11 (decrease) | `decrease` | done; needs 3 invariants the paper leaves implicit (§3.2, §3.3) |
| Lemma 5.12 (increase) | `increase` | done; subterm invariant made explicit (§3.5) |
| Theorem 5.13 | `rknl_bilinear`, `rknl_bilinear_size`, `rknl_potential_bound` | done, machine-level count of β-transitions (§3.6) |
| Lemma 5.14, "never gets stuck" | `RKNL/Progress.v`: `progress`, `progress_reachable` | done, needs invariants (§3.7) |
| Lemma 5.14, "within a finite number of steps" | `rknl_no_silent_loop`, `overhead_terminates` | done |
| Table 2 (27 steps, result `c (λz0.z0) (λz0.z0)`) | `RKNL/Examples.v`: `table2_steps`, `table2_result` | reproduced exactly |
| Figure 1 (potential starts at 66, decreases off β) | `table2_potential_start`, `table2_potential_decreases` | reproduced (modulo GC, §6) |
| Table 3 (five families, 1 ≤ n ≤ 9) | `table3_*` | all five closed forms reproduced exactly |
| Lemmas 5.1–5.10, 5.14 (second half), 5.15, 5.16 | — | not formalized (§7) |

Generic, reusable layers (independent of RKNL): `Framework/Potential.v`
(amortized bound for any labeled transition system), `Framework/Store.v`
(store with reachability graph and acyclicity), `Prelude/Sum.v`,
`Lambda/Terms.v` (weight-parameterized term potential).

---

## 2. Verdict on the paper's complexity analysis

**No error was found in the results.** Lemma 5.11, Lemma 5.12 and
Theorem 5.13 are true as stated (with the interpretation of |ρ|β discussed
in §3.6), and the arithmetic of the eleven inequalities in the proof of
Lemma 5.11 checks out line by line.

**The proofs are incomplete as written.** The pen-and-paper argument uses
several properties of reachable configurations that are neither stated
nor proved in the paper, and one that is delegated to the ghost machine
without being spelled out.  All of them are true and are now proved as
invariants (`RKNL/Invariants.v`).  The list, from most to least
significant:

1. *No black holes* (needed by Lemma 5.11, cases (3) and (7)) — §3.2.
2. *Memoized abstractions are terms* (needed by Lemma 5.11, case (8)) — §3.3.
3. *Table 1 is nondeterministic as printed*; the intended side condition
   on (7)/(8) is implicit — §3.1.
4. The store potential of Table 6 is not a function of the configuration
   alone — §3.4.
5. *Closure terms are subterms of t₀* (Lemma 5.12) — §3.5.
6. Theorem 5.13 counts normal-order β-steps but the proof bounds
   (6)-transitions — §3.6.
7. "Pattern matching is exhaustive" (Lemma 5.14) is only true on
   reachable configurations — §3.7.

---

## 3. Issues found, in detail

### 3.1 Table 1 is nondeterministic as printed (imprecision, presentation)

Rules (7) and (8) are written for an arbitrary stack `s`.  They therefore
overlap with

* rule (6) when the top of the stack is an argument frame `□c` — the
  prose of Section 4 acknowledges this ("They apply when … there is no
  argument on the stack (so that transition (6) does not apply)");
* rule (5) when the top of the stack is an update frame `ℓ:=□` — this
  overlap is not mentioned.  Table 2, step 12→13, shows the intended
  priority: the configuration has `x:=□` on top, an annotated abstraction
  in focus and `σ(d) = ⊥%`, and the machine takes (5), not (7).

In the ghost machine RKNLi both rules require the frame `⌈□⌉` on top, and
in reachable RKNLi configurations `⌈□⌉` is always immediately followed by
`[]`, `λx.□` or `a□`.  So the intended machine fires (7)/(8) exactly at
*reification points*: when the stack is empty or starts with `λx.□` or
`t□`.  The formalization adds this side condition (`reify_pos` in
`Machine.v`, premise of `S7`/`S8`).  With it, the applicable rule is unique
(`step_rule_det`), which is what Section 5.6 asserts.

Impact on the results: none.  No complexity proof uses the side
condition; the bounds hold for the unrestricted machine as well.  The
side condition matters for determinism (5.6) and for the correspondence
with the derived Racket code.

### 3.2 Lemma 5.11, cases (3) and (7): the "no black hole" invariant (gap)

The proof of case (3) writes `Φσ(k) = Φσ(k') + Φt(t)`: the thunk at
`ℓ = e(x)` stops contributing once `ℓ:=□` is pushed.  This is only true if
`ℓ:=□ ∉ s` *before* the transition, i.e. if the thunk being forced is not
already being forced.  Otherwise `ℓ` contributes 0 both before and after,
and the potential *increases* by `Φt(t) − 1 ≥ 1`.  Case (7) needs the
analogous fact for the abstraction being normalized.  Table 6 does
contain the side condition `ℓ:=□ ∉ s` in the definition of Φσ, but the
paper never argues that the location involved in (3)/(7) satisfies it.

For pure λ-terms without recursive bindings this holds, but the proof is
not trivial: memoized values may point to locations allocated *after*
the location they are stored at, so no creation-time ordering works.
The formalization proves it with two invariants (`Invariants.v`):

* `sacyclic`: the reachability graph of the store (edge `ℓ → ℓ'` when `ℓ'`
  occurs in the environment stored at `ℓ`) is acyclic;
* `frame_inv`: for every update frame `ℓ:=□` on the stack, `ℓ` is not
  reachable from the focus nor from the frames above that update frame.

Acyclicity is preserved by (5) because of `frame_inv`, and `frame_inv` is
re-established after (3) because of acyclicity.  The generic graph lemmas
are in `Framework/Store.v` (`reach_set_decomp`, `acyclic_set`,
`acyclic_alloc`).  The two consequences used in `decrease` are
`no_black_hole_3` and `no_black_hole_7`.

A by-product: update frames are unique on the stack (`FI_no_dup`), and
locations under evaluation are never memoized (`shape_inv`, first
component).

### 3.3 Lemma 5.11, case (8): memoized abstractions are terms (gap)

Case (8) reads `1 + Φs + Φσ > 0 + Φs + Φσ`, i.e. the value `v` read from
`σ(ℓ) = v!` has potential `Φv(v) = 0`, hence is a term rather than an
annotated abstraction.  In Table 1 nothing prevents `σ(ℓ) = (ℓ':=(λy.u,e'))!`
syntactically; the fact comes from the ghost machine (Table 5: `σ'` stores
normal terms), via Lemma 5.4, which is stated without proof.

The formalization proves a lightweight version of the shape invariant
directly on RKNL (`shape_inv`): for an update frame whose location holds
a placeholder, the frames above it end with the `λx̌.□` frame pushed by
the same (7)-transition, or that frame has just been popped by (11) and
the focus is a term.  Combined with `annot_inv` (an annotated abstraction
`ℓ:=(λx.t,e)` agrees with the placeholder at `ℓ`, or `ℓ` holds `n!` for a
term `n`) this gives case (8).

### 3.4 Table 6: Φσ is not a function of the configuration (imprecision)

Φσ(k) sums, over locations `ℓ ∈ k`, the potential of thunks and, for
placeholder locations, `2 + Φt(t)` "where `ℓ:=(λx.t,e) ∈ k`".  Two things
are left informal: what "`∈ k`" means (occurrence? reachability? — the
text on the plot says garbage-collected locations are not counted), and
the fact that the closure of a placeholder is recovered from an
occurrence of the annotated abstraction somewhere in `k`, which requires
that all such occurrences agree (true, but an invariant).

Formal choice: the placeholder records the closure as a ghost field
(`SAbs x t e`, never read by the machine; transition (7) only tests that
the location holds a placeholder), and Φσ sums over **all allocated
locations**, with the `ℓ:=□ ∉ s` side condition kept.  This potential
dominates the paper's and satisfies Lemmas 5.11/5.12 with the same
constants, so Theorem 5.13 is unchanged.  Consequence for Figure 1:
because garbage placeholders are kept, the formal potential increases at
β-steps (by `Φt(t) − 3` for the applied body `t`), whereas the plotted
one does not; see §6.

### 3.5 Lemma 5.12 (increase) (two minor points)

* The proof says "Table 5 shows that abstractions are only constructed
  when rebuilding normal forms, which cannot be applied.  Therefore any
  applied abstraction has to be a subterm of the source term".  This is
  correct; the formalization proves it as an explicit invariant on RKNL
  itself (`sub_inv t0`: every term inside a closure, annotated
  abstraction or placeholder is a subterm of `t0`), so the ghost machine
  is not needed.
* "Here Φσ(k') = Φσ(k) + Φt(t₂)" is an equality only when the applied
  abstraction still occurs in `k'` under the paper's reading of `∈ k`; in
  general it is `≤`, which suffices.  With the all-locations potential
  it is an equality.

### 3.6 Theorem 5.13: what |ρ|β counts (interpretation)

The theorem defines |ρ|β as "the number of normal-order β-reductions from
t₀ to k'_k" (the decoding), while Lemmas 5.11/5.12 count
(6)-transitions.  The two differ: by Lemma 5.7, bypass transitions (4)
and (8) decode to zero *or more* normal-order steps (normal order
recomputes shared arguments), and by Lemma 5.6 each (6) decodes to
exactly one.  Hence #(6) ≤ |ρ|β (using determinism of normal order to
make |ρ|β well defined), and the machine-level bound

    |ρ| ≤ (#(6)-transitions in ρ + 1) · Φt(t₀)

implies the printed statement.  The formalization proves the
machine-level (stronger) statement: `rknl_bilinear` with
`nbeta ls = ncostly is_beta ls`.  Deriving the printed form needs the
soundness decoding, which is future work.

### 3.7 Lemma 5.14: "the pattern matching of the machine is exhaustive"

For Table 1 taken literally this is false: `⟨(x,e), s, σ⟩▽` with
`σ(e(x)) = ⊥%`, or `⟨ℓ:=(λx.t,e), s, σ⟩△` with `σ(ℓ) = c%`, are stuck.
The claim is true on reachable configurations; the paper again points to
Table 5.  `progress` proves it from `env_inv` (environments point to
thunks or memoized values) and `annot_inv`.

### 3.8 Arithmetic of Lemma 5.11 (checked, correct)

All eleven displayed inequalities are correct; the formal proof follows
them case by case (`decrease`).  Cases (2) and (6) additionally need
that the freshly allocated location has no update frame on the stack
(`upd_in_fresh`, from well-scopedness), which is obvious and unstated.

### 3.9 Definition of `pred` in Section 4.2 (ambiguity resolved)

In a text extraction of the paper the underlines on `K̲` are lost.  Table
3 is reproduced exactly with `pred := λn.λf.λx. (n (λe. pair (e K̲) (f (e K̲))) (pair x x)) K`
(both inner occurrences underlined, the standard pairs-based
predecessor).  The reading with `K` inside gives `26n + 45` and is
therefore not the term used in the paper.

---

## 4. Design decisions and deviations (all documented in the sources)

1. **Ghost closure in placeholders** (`SAbs x t e` for `⊥%`).  Never read
   by the machine; needed by the potential (§3.4).  `annot_inv` proves the
   annotation on any occurrence of `ℓ:=(λx.t,e)` agrees with the ghost.
2. **Side condition `reify_pos s` on (7)/(8)** (§3.1).  Not used by any
   complexity proof.
3. **Fresh variables**: transition (7) chooses `x̌` nondeterministically
   (any variable).  Every result is universally quantified over transition
   sequences, so it transfers to any deterministic name supply; the
   executable machine uses `x̌ := base + ℓ₂`.  A soundness proof would
   have to add a freshness premise.
4. **Store potential over all allocated locations** (§3.4).
5. **Representation**: variables and locations are `nat`; environments are
   association lists (later bindings shadow earlier ones; `locs_env`
   over-approximates reachable locations, harmless); the store is a total
   function with an allocation counter and a default for unallocated
   locations; `wf_conf` keeps everything well scoped.
6. **Labels**: transitions carry the rule number (`rule`), the two cases of
   (4) share `R4`; `is_beta` selects `R6`.  This makes "the number of
   (6)-transitions" a count of labels.
7. **No decoding/history**: unlike Section 5.1, nothing here depends on
   the execution history; all properties are invariants of single
   configurations.

---

## 5. Correspondence of statements

| Paper statement | Coq statement |
|---|---|
| `Φt`, Table 6 | `Φt := tpot 3 4 2` with `Φt_var`, `Φt_app`, `Φt_lam` |
| `Φv`, `Φs` | `Φv`, `Φs` (verbatim) |
| `Φσ(k)` | `Φσ s σ = Σ_{ℓ < next} contrib s ℓ (σ ℓ)`, `contrib` implements the two sums with `ℓ:=□ ∉ s` as `upd_in ℓ s = false` |
| `Φk` | `Φk` (verbatim) |
| Lemma 5.11: `k →(ι) k'`, ι ≠ 6 ⇒ `Φk(k) > Φk(k')` | `decrease : Inv t0 k -> step r k k' -> is_beta r = false -> Φk k' < Φk k` |
| Lemma 5.12: `k →(6) k'` ⇒ `Φk(k) + Φt(t0) > Φk(k')` | `increase : Inv t0 k -> step R6 … -> Φk k' < Φk k + Φt t0` |
| Theorem 5.13: `|ρ| ≤ (|ρ|β + 1)·Φt(t0)` | `rknl_bilinear : path step (load t0) ls k' -> length ls <= (nbeta ls + 1) * Φt t0` |
| "potential of the input term is bounded by its size times a constant" | `Φt_size : Φt t <= 4 * size t`, `rknl_bilinear_size` |
| Lemma 5.14, no stuck states | `progress`, `progress_reachable` |
| Lemma 5.14, "(4),(6),(8) executed within a finite number of steps" | `rknl_no_silent_loop`, `overhead_terminates` |
| §5.6 determinism | `step_rule_det` |
| Table 2 | `table2_steps`, `table2_result`, `table2_potential_*`, `table2_bound` |
| Table 3 | `table3_cn_c2_I`, `table3_pred_cn`, `table3_cn_omega`, `table3_cn_dub_I`, `table3_cn_dub_Ix`, `table3_final` |

The invariant `Inv t0` (`Invariants.v`) is the conjunction of
`wf_conf`, `sacyclic`, `frame_inv`, `shape_inv`, `annot_inv`, `env_inv`,
`sub_inv t0`; `Inv_load` and `Inv_step` show it holds on all reachable
configurations.

---

## 6. Empirical validation of the encoding

`Exec.v` defines a deterministic `step_fn` proved sound and complete
w.r.t. `step`, and a fuelled `run` whose count is the length of a `path`
(`run_path`).  Checked by `vm_compute` in `Examples.v`:

* Table 2: 27 transitions, result `c (λz₀.z₀) (λz₀.z₀)` with the same fresh
  name in both copies (memoization), as in the paper.
* Figure 1: `Φk(load t) = 66 = Φt(t)`; the potential strictly decreases on
  each non-β transition.  Trace (potential before each step, rule):
  66 R1, 65 R2, 64 R6, 73 R1, 72 R1, 71 R4, 69 R9, 68 R3, 67 R1, 66 R2,
  65 R6, 77 R2, 76 R5, 75 R7, 74 R1, 73 R2, 72 R6, 71 R3, 70 R4, 68 R5,
  67 R11, 66 R5, 65 R10, 64 R9, 63 R4, 62 R8, 61 R10, 60 final.
  The three increases (64→73, 65→77) and the decrease 72→71 at the β
  steps are `Φt(t) − 3` for bodies `c x x`, `λz.I z`, `x`; the paper's
  plot subtracts the garbage placeholders and hence never increases.
* Table 3: all five closed forms hold for n = 1..9
  (`10·2ⁿ+5n+5`, `30n+41`, `9n+15`, `18n+15`, `18n+20`).

These agreements make it very unlikely that the formal machine deviates
from the one the authors ran.

---

## 7. Not formalized (future work)

* Sections 5.1–5.3: decoding and soundness (Lemmas 5.1–5.10).  The
  history-dependent decoding of Table 4 is the main obstacle; an
  alternative store-based decoding (as the paper itself suggests in
  "Alternative decodings") would fit the present invariant-based style
  better.
* Lemma 5.4 as a bisimulation with RKNLi; here only the consequences
  actually needed were proved directly on RKNL.
* Second half of Lemma 5.14 and Theorem 5.15 (completeness): needs
  soundness plus determinism/completeness of normal order.
* Section 5.6 (KL correspondence, Lemma 5.16).
* The RAM-model quasibilinear claim at the end of §5.4 (cost of
  environment operations) — informal in the paper.

---

## 8. Reusing the framework for other machines

* `Framework/Potential.v`: instantiate `conf`, `label`, `step`, an
  invariant with its preservation lemma, `costly`, `Phi`, `B`, and the two
  inequalities; obtain `potential_bound`, `potential_bound_init`,
  `no_silent_loop`.
* `Framework/Store.v`: instantiate the storable type with a `locs`
  function; obtain allocation/update lemmas and the reachability/
  acyclicity theory used for "no black hole" arguments (KL, lazy Krivine,
  strong CbV with memoization, …).
* `Lambda/Terms.v`: `tpot w_app w_lam w_var` with subterm monotonicity and
  the size bound, for machines with other constants.
* `RKNL/Invariants.v`: the proof pattern (locs of a configuration, frame
  invariant `FI` with its push/pop/set/alloc lemmas) transfers to other
  stack-and-store machines.

---

## 9. Chronology

1. Read the paper; identified the implicit assumptions of Lemma 5.11
   before writing code (§3.2, §3.3, §3.4).
2. Built the generic layers (`Sum`, `Potential`, `Store`, `Terms`).
3. Encoded Table 1; noticed the (5)/(7) overlap while checking
   determinism, confirmed the intended priority against Table 2.
4. Proved the seven invariants.  The shape invariant was added when the
   potential proof for case (8) revealed the need for `Φv(v) = 0`.
5. Proved Lemmas 5.11, 5.12 and Theorem 5.13; progress.
6. Built the executable machine and reproduced Tables 2 and 3; resolved
   the `pred` reading.

## 10. Suggested next steps

1. Soundness via a store-based decoding (§7), giving the printed form of
   Theorem 5.13 and Theorem 5.15.
2. Instantiate the framework with KL (Table 7) and prove Lemma 5.16.
3. Extract `step_fn` to OCaml for larger experiments (the machine is
   already executable inside Coq).
