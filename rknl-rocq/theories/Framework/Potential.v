(** * A generic potential-function framework for abstract machines

    This file is independent of the lambda calculus.  It packages the
    amortized argument used in Section 5.4 of

      Biernacka, Charatonik, Drab, _A Simple and Efficient
      Implementation of Strong Call by Need by an Abstract Machine_,
      ICFP 2022

    into a reusable statement about an arbitrary labeled transition
    system:

    - transitions carry labels; a boolean [costly] singles out the
      transitions we want to count against (the [beta]-transitions);
    - an invariant [Inv] holds on the initial configuration and is
      preserved by every transition (so it holds on all reachable
      configurations);
    - a potential [Phi] on configurations strictly decreases on every
      non-costly transition and increases by less than a constant [B]
      on every costly one.

    Then any transition sequence of length [n] with [b] costly steps
    satisfies [n <= (b + 1) * B] whenever the initial potential is at
    most [B].  Instantiated with RKNL this is exactly Theorem 5.13. *)

Require Import List Arith Lia.
Import ListNotations.

Section LTS.
  Variable conf : Type.
  Variable label : Type.
  Variable step : label -> conf -> conf -> Prop.

  (** Finite transition sequences, recorded as the list of labels. *)
  Inductive path : conf -> list label -> conf -> Prop :=
  | path_refl : forall k, path k [] k
  | path_step : forall l k k' ls k'',
      step l k k' -> path k' ls k'' -> path k (l :: ls) k''.

  Definition reachable (k0 k : conf) : Prop := exists ls, path k0 ls k.

  Lemma path_trans : forall k1 ls1 k2 ls2 k3,
    path k1 ls1 k2 -> path k2 ls2 k3 -> path k1 (ls1 ++ ls2) k3.
  Proof.
    intros k1 ls1 k2 ls2 k3 H1; revert ls2 k3.
    induction H1; intros; simpl; auto.
    econstructor; eauto.
  Qed.

  Lemma path_snoc : forall k ls k' l k'',
    path k ls k' -> step l k' k'' -> path k (ls ++ [l]) k''.
  Proof.
    intros; eapply path_trans; eauto.
    econstructor; eauto; constructor.
  Qed.

  Section Invariant.
    Variable Inv : conf -> Prop.
    Hypothesis Inv_step : forall l k k', Inv k -> step l k k' -> Inv k'.

    Lemma Inv_path : forall k ls k', Inv k -> path k ls k' -> Inv k'.
    Proof.
      intros k ls k' HI HP; induction HP; eauto.
    Qed.

    Lemma Inv_reachable : forall k0 k, Inv k0 -> reachable k0 k -> Inv k.
    Proof.
      intros k0 k HI [ls HP]; eapply Inv_path; eauto.
    Qed.
  End Invariant.

  Section Potential.
    Variable Inv : conf -> Prop.
    Hypothesis Inv_step : forall l k k', Inv k -> step l k k' -> Inv k'.

    (** Which transitions are charged (e.g. beta-transitions). *)
    Variable costly : label -> bool.
    Variable Phi : conf -> nat.
    (** Bound on the potential increase of a costly transition. *)
    Variable B : nat.

    Hypothesis Phi_dec : forall l k k',
      Inv k -> step l k k' -> costly l = false -> Phi k' < Phi k.
    Hypothesis Phi_inc : forall l k k',
      Inv k -> step l k k' -> costly l = true -> Phi k' < Phi k + B.

    Definition ncostly (ls : list label) : nat := length (filter costly ls).

    Lemma ncostly_cons : forall l ls,
      ncostly (l :: ls) = (if costly l then 1 else 0) + ncostly ls.
    Proof.
      intros; unfold ncostly; simpl; destruct (costly l); reflexivity.
    Qed.

    (** The core amortization inequality: every step costs one unit of
        potential except the costly ones, which may add [B]. *)
    Theorem potential_bound : forall k ls k',
      Inv k -> path k ls k' ->
      length ls + Phi k' <= Phi k + ncostly ls * B.
    Proof.
      intros k ls k' HI HP; induction HP.
      - unfold ncostly; simpl; lia.
      - assert (HI' : Inv k') by (eapply Inv_step; eauto).
        specialize (IHHP HI').
        rewrite ncostly_cons; simpl.
        destruct (costly l) eqn:Hc.
        + assert (Phi k' < Phi k + B) by (eapply Phi_inc; eauto).
          simpl in *. lia.
        + assert (Phi k' < Phi k) by (eapply Phi_dec; eauto).
          simpl in *. lia.
    Qed.

    (** Bilinear bound from an initial configuration whose potential
        is at most [B]. *)
    Corollary potential_bound_init : forall k0 ls k',
      Inv k0 -> Phi k0 <= B -> path k0 ls k' ->
      length ls <= (ncostly ls + 1) * B.
    Proof.
      intros k0 ls k' HI HB HP.
      pose proof (potential_bound k0 ls k' HI HP).
      rewrite Nat.mul_add_distr_r. lia.
    Qed.

    (** No "silent loops": a sequence without costly transitions is
        bounded by the potential of its starting point. *)
    Corollary no_silent_loop : forall k ls k',
      Inv k -> path k ls k' -> ncostly ls = 0 -> length ls <= Phi k.
    Proof.
      intros k ls k' HI HP Hn.
      pose proof (potential_bound k ls k' HI HP). rewrite Hn in *. lia.
    Qed.
  End Potential.
End LTS.

Arguments path {conf label}.
Arguments reachable {conf label}.
Arguments ncostly {label}.
