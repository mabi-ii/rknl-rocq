(** * Pure lambda terms with named variables

    Terms as in Section 2 of the paper: [t ::= x | t1 t2 | λx.t].
    We use natural numbers as identifiers.  Alpha-conversion plays no
    role in the complexity analysis, so terms are plain syntax trees. *)

Require Import List Arith Lia.
Import ListNotations.

Definition var := nat.

Inductive term : Type :=
| Var : var -> term
| App : term -> term -> term
| Lam : var -> term -> term.

(** Number of nodes of a term, [|t|] in the paper. *)
Fixpoint size (t : term) : nat :=
  match t with
  | Var _ => 1
  | App t1 t2 => 1 + size t1 + size t2
  | Lam _ t => 1 + size t
  end.

(** ** The (reflexive) subterm relation *)

Inductive subterm : term -> term -> Prop :=
| sub_refl  : forall t, subterm t t
| sub_app_l : forall t t1 t2, subterm t t1 -> subterm t (App t1 t2)
| sub_app_r : forall t t1 t2, subterm t t2 -> subterm t (App t1 t2)
| sub_lam   : forall t x t', subterm t t' -> subterm t (Lam x t').

Lemma subterm_trans : forall t1 t2 t3,
  subterm t1 t2 -> subterm t2 t3 -> subterm t1 t3.
Proof.
  intros t1 t2 t3 H12 H23; induction H23.
  - assumption.
  - apply sub_app_l; auto.
  - apply sub_app_r; auto.
  - apply sub_lam; auto.
Qed.

Lemma subterm_app_l : forall t1 t2 t, subterm (App t1 t2) t -> subterm t1 t.
Proof. intros; eapply subterm_trans; eauto; apply sub_app_l, sub_refl. Qed.

Lemma subterm_app_r : forall t1 t2 t, subterm (App t1 t2) t -> subterm t2 t.
Proof. intros; eapply subterm_trans; eauto; apply sub_app_r, sub_refl. Qed.

Lemma subterm_lam : forall x t' t, subterm (Lam x t') t -> subterm t' t.
Proof. intros; eapply subterm_trans; eauto; apply sub_lam, sub_refl. Qed.

Lemma subterm_size : forall t t', subterm t t' -> size t <= size t'.
Proof. induction 1; simpl; lia. Qed.

(** ** A weighted potential on terms

    [Φt] of Table 6 is the instance [w_app = 3], [w_lam = 4],
    [w_var = 2]; we keep the weights abstract so that the same
    development can serve other machines with other constants. *)

Section TermPotential.
  Variable w_app w_lam w_var : nat.

  Fixpoint tpot (t : term) : nat :=
    match t with
    | Var _ => w_var
    | App t1 t2 => w_app + tpot t1 + tpot t2
    | Lam _ t => w_lam + tpot t
    end.

  Lemma tpot_subterm : forall t t', subterm t t' -> tpot t <= tpot t'.
  Proof. induction 1; simpl; lia. Qed.

  (** The potential of a term is linear in its size. *)
  Lemma tpot_size : forall M, w_app <= M -> w_lam <= M -> w_var <= M ->
    forall t, tpot t <= M * size t.
  Proof.
    intros M Ha Hl Hv t; induction t; simpl; nia.
  Qed.
End TermPotential.
