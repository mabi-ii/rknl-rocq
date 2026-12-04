(** * An executable RKNL

    A deterministic step function [step_fn], proved sound with respect
    to the relation [step] of [Machine.v] ([step_fn_sound]) and complete
    on it ([step_fn_complete], up to the choice of the fresh variable
    in (7)).  Fresh variables are taken as [base + ℓ] where [ℓ] is the
    location allocated by the same transition; with [base] larger than
    every variable of the input term they never clash.

    [run] iterates [step_fn] with fuel and counts the transitions;
    [run_path] connects the count to a [path] of the relation, so the
    step counts computed in [Examples.v] are step counts of the
    formal machine, covered by Theorem 5.13. *)

Require Import List Arith Lia.
Import ListNotations.
From RKNL Require Import Framework.Potential Framework.Store Lambda.Terms RKNL.Machine.

Definition step_fn (base : var) (k : conf) : option (rule * conf) :=
  match k with
  | CEval (App t1 t2) e s σ =>
      Some (R1, CEval t1 e (FArg t2 e :: s) σ)
  | CEval (Lam x t) e s σ =>
      Some (R2, CApply (VAbs (st_next σ) x t e) s (alloc σ (SAbs x t e)))
  | CEval (Var x) e s σ =>
      match lookup x e with
      | None => Some (R4, CApply (VTerm (Var x)) s σ)
      | Some l =>
          match st_get σ l with
          | SThunk t2 e2 => Some (R3, CEval t2 e2 (FUpd l :: s) σ)
          | SDone v => Some (R4, CApply v s σ)
          | SAbs _ _ _ => None
          end
      end
  | CApply v (FUpd l :: s) σ =>
      Some (R5, CApply v s (set σ l (SDone v)))
  | CApply (VAbs l x t e) (FArg t2 e2 :: s) σ =>
      Some (R6, CEval t ((x, st_next σ) :: e) s (alloc σ (SThunk t2 e2)))
  | CApply (VTerm t) (FArg t2 e2 :: s) σ =>
      Some (R9, CEval t2 e2 (FApp t :: s) σ)
  | CApply (VTerm t2) (FApp t1 :: s) σ =>
      Some (R10, CApply (VTerm (App t1 t2)) s σ)
  | CApply (VTerm t) (FLam x :: s) σ =>
      Some (R11, CApply (VTerm (Lam x t)) s σ)
  | CApply (VTerm t) [] σ => None
  | CApply (VAbs l x t e) s σ =>
      match st_get σ l with
      | SAbs _ _ _ =>
          let x' := base + st_next σ in
          Some (R7, CEval t ((x, st_next σ) :: e)
                          (FLam x' :: FUpd l :: s)
                          (alloc σ (SDone (VTerm (Var x')))))
      | SDone v => Some (R8, CApply v s σ)
      | SThunk _ _ => None
      end
  end.

Theorem step_fn_sound : forall base k r k',
  step_fn base k = Some (r, k') -> step r k k'.
Proof.
  intros base k r k' H.
  destruct k as [t e s σ | v s σ].
  - destruct t as [x | t1 t2 | x t]; simpl in H.
    + destruct (lookup x e) as [l |] eqn:Hlk.
      * destruct (st_get σ l) eqn:Hget; inversion H; subst; econstructor; eauto.
      * inversion H; subst; constructor; auto.
    + inversion H; subst; constructor.
    + inversion H; subst; constructor.
  - destruct s as [| [t2 e2 | t1 | x' | l'] s']; destruct v as [t | l x t e]; simpl in H;
      try discriminate;
      try (inversion H; subst; constructor; auto; fail);
      destruct (st_get σ l) eqn:Hget; inversion H; subst;
      solve [ eapply S7; eauto; simpl; auto | eapply S8; eauto; simpl; auto ].
Qed.

Theorem step_fn_complete : forall base r k k',
  step r k k' -> exists k'', step_fn base k = Some (r, k'').
Proof.
  intros base r k k' H; inversion H; subst;
    try match goal with
        | Hr : reify_pos ?s |- _ =>
            destruct s as [| [? ? | ? | ? | ?] ?]; simpl in Hr; try contradiction
        end;
    try match goal with v : value |- _ => destruct v end;
    simpl;
    repeat match goal with
           | Hl : lookup _ _ = _ |- _ => rewrite Hl
           | Hg : st_get _ _ = _ |- _ => rewrite Hg
           end;
    eexists; reflexivity.
Qed.

(** ** A fuelled runner counting transitions *)

Fixpoint run (base : var) (fuel : nat) (k : conf) : nat * conf :=
  match fuel with
  | 0 => (0, k)
  | S fuel' =>
      match step_fn base k with
      | None => (0, k)
      | Some (_, k') => let (n, kf) := run base fuel' k' in (S n, kf)
      end
  end.

Lemma run_path : forall base fuel k n kf,
  run base fuel k = (n, kf) -> exists ls, path step k ls kf /\ length ls = n.
Proof.
  intros base fuel; induction fuel; intros k n kf H; simpl in H.
  - inversion H; subst; exists []; split; [constructor | reflexivity].
  - destruct (step_fn base k) as [[r k'] |] eqn:Hs.
    + destruct (run base fuel k') as [n' kf'] eqn:Hr; inversion H; subst.
      destruct (IHfuel k' n' kf Hr) as [ls [HP Hl]].
      exists (r :: ls); split; [econstructor; eauto; apply (step_fn_sound base); auto | simpl; auto].
    + inversion H; subst; exists []; split; [constructor | reflexivity].
Qed.

(** Number of transitions of the run (with enough fuel), and the
    final configuration. *)
Definition steps (base fuel : nat) (t : term) : nat := fst (run base fuel (load t)).
Definition result (base fuel : nat) (t : term) : conf := snd (run base fuel (load t)).

Definition is_final (k : conf) : bool :=
  match k with CApply (VTerm _) [] _ => true | _ => false end.

Lemma is_final_final : forall k, is_final k = true -> final k.
Proof.
  intros [| [t | ] [| ] σ] H; simpl in H; try discriminate; exists t, σ; auto.
Qed.
