(** * Finite sums over an initial segment of [nat]

    [sum_upto n f = f 0 + f 1 + ... + f (n-1)].

    Used to define store potentials as sums over all allocated
    locations.  The two lemmas below are all that is needed:
    extensionality below [n], and the effect of changing [f] at a
    single index. *)

Require Import Arith Lia.

Fixpoint sum_upto (n : nat) (f : nat -> nat) : nat :=
  match n with
  | 0 => 0
  | S n' => sum_upto n' f + f n'
  end.

Lemma sum_upto_ext : forall n f g,
  (forall i, i < n -> f i = g i) -> sum_upto n f = sum_upto n g.
Proof.
  induction n; intros f g H; simpl; auto.
  rewrite (IHn f g); [| intros; apply H; lia].
  rewrite (H n); auto.
Qed.

(** If [f] and [g] agree everywhere below [n] except at [i], then the
    sums differ exactly by the difference at [i]. *)
Lemma sum_upto_update : forall n f g i,
  i < n ->
  (forall j, j < n -> j <> i -> f j = g j) ->
  sum_upto n f + g i = sum_upto n g + f i.
Proof.
  induction n; intros f g i Hi H; simpl.
  - lia.
  - destruct (Nat.eq_dec i n) as [-> | Hne].
    + rewrite (sum_upto_ext n f g); [lia |].
      intros j Hj; apply H; lia.
    + assert (Hn : f n = g n) by (apply H; lia).
      assert (IH := IHn f g i ltac:(lia) ltac:(intros j Hj Hji; apply H; lia)).
      lia.
Qed.

Lemma sum_upto_S : forall n f, sum_upto (S n) f = sum_upto n f + f n.
Proof. reflexivity. Qed.
