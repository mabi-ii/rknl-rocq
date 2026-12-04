# rknl-rocq — a verified complexity analysis of the RKNL abstract machine

[![build](https://github.com/YOUR-USERNAME/rknl-rocq/actions/workflows/build.yml/badge.svg)](https://github.com/YOUR-USERNAME/rknl-rocq/actions/workflows/build.yml)

A Coq/Rocq formalization of the complexity results of

> Małgorzata Biernacka, Witold Charatonik, Tomasz Drab.
> *A Simple and Efficient Implementation of Strong Call by Need by an
> Abstract Machine.* Proc. ACM Program. Lang. 6, ICFP, Article 94 (2022).
> https://doi.org/10.1145/3549822
>
> Extended version: J. Funct. Program. 36 (2026).

RKNL is a reasonable abstract machine for strong call by need.  The paper
proves (Section 5.4) that it simulates normal order in a number of steps
bilinear in the number of β-steps and the size of the input term.  This
development verifies that argument, makes the invariants it relies on
explicit, and reproduces the paper's example execution (Table 2) and
empirical step counts (Table 3) on the formal machine.  See `LOG.md` for
the detailed correspondence with the paper and for the gaps and
imprecisions found.

## Main results

```coq
(* Lemma 5.11 *)
Lemma decrease : forall t0 r k k',
  Inv t0 k -> step r k k' -> is_beta r = false -> Φk k' < Φk k.

(* Lemma 5.12 *)
Lemma increase : forall t0 r k k',
  Inv t0 k -> step r k k' -> is_beta r = true -> Φk k' < Φk k + Φt t0.

(* Theorem 5.13: |ρ| ≤ (|ρ|β + 1) · Φt(t0), with Φt(t0) ≤ 4·|t0| *)
Theorem rknl_bilinear : forall t0 ls k',
  path step (load t0) ls k' -> length ls <= (nbeta ls + 1) * Φt t0.
Corollary rknl_bilinear_size : forall t0 ls k',
  path step (load t0) ls k' -> length ls <= (nbeta ls + 1) * (4 * size t0).

(* Lemma 5.14 (first half): reachable configurations are final or can step *)
Theorem progress : forall t0 k, Inv t0 k -> final k \/ exists r k', step r k k'.
```

All theorems are closed under the global context (no axioms, no
`Admitted`).  `make sanity` checks this mechanically: it runs
`Print Assumptions` on the 25 headline results in `test/Sanity.v` and
fails unless every one of them is axiom-free.

## Layout

```
theories/
  Prelude/Sum.v            finite sums over [0,n)
  Framework/Potential.v    generic amortized step bound for labeled transition systems
  Framework/Store.v        generic store: allocation, well-scopedness, reachability, acyclicity
  Lambda/Terms.v           λ-terms, subterm relation, weight-parameterized term potential
  RKNL/Machine.v           the RKNL machine (Table 1), rule determinism
  RKNL/Invariants.v        invariants of reachable configurations (incl. "no black holes")
  RKNL/Complexity.v        Table 6, Lemmas 5.11/5.12, Theorem 5.13
  RKNL/Progress.v          Lemma 5.14 (no stuck states, no silent loops)
  RKNL/Exec.v              executable step function, sound & complete w.r.t. the relation
  RKNL/Examples.v          Tables 2 and 3 reproduced by computation
test/Sanity.v              axiom audit (`make sanity`)
LOG.md                     verification log (issues found, design decisions)
```

The `Framework/` and `Prelude/` files do not depend on RKNL and are
meant to be reused for other machines and strategies; `LOG.md` §8
explains how.

## Building

Requires Coq ≥ 8.18 or Rocq ≥ 9.0 (tested with Coq 8.18.0).

```
make          # generates Makefile.coq with coq_makefile / rocq makefile
make sanity   # axiom audit: all headline results closed under the global context
make clean
```

Continuous integration builds the development and runs the audit on
Coq 8.18, Coq 8.20 and Rocq 9.0 on every push.

`Examples.v` runs the machine with `vm_compute` on the five term
families of Table 3 for n = 1..9; it takes a few seconds.

## Notes on the encoding

Two points where the formal machine is more explicit than the printed
Table 1 (details in `LOG.md` §3):

* transitions (7) and (8) fire only when the top of the stack is empty,
  `λx.□` or `t□` (as the prose and the ghost machine RKNLi prescribe);
* the placeholder `⊥%` records the abstraction whose normal form it will
  hold, a ghost annotation used only by the potential function.

## License

MIT — see `LICENSE`.  If you use this development, please cite the
paper above.
