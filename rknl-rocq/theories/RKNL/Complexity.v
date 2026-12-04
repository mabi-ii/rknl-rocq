(** * Complexity of RKNL: Section 5.4 of the paper

    - [Φt], [Φv], [Φs], [Φσ], [Φk]: the potential functions of Table 6;
    - [decrease]: Lemma 5.11;
    - [increase]: Lemma 5.12;
    - [rknl_bilinear]: Theorem 5.13, [|ρ| <= (|ρ|β + 1) · Φt(t0)];
    - [rknl_bilinear_size]: the same with [Φt(t0) <= 4·|t0|] made explicit.

    On the store potential.  Table 6 sums over locations "[ℓ ∈ k]" and
    recovers, for a placeholder location [ℓ], the abstraction
    [ℓ := (λx.t, e)] from an occurrence in [k].  Here [Φσ] sums over
    _all_ allocated locations and reads the abstraction from the ghost
    annotation of the placeholder ([SAbs x t e]).  This potential
    dominates the paper's one (it counts at least the same locations)
    and satisfies the same inequalities, so the bound of Theorem 5.13
    is unchanged. *)

Require Import List Arith Lia.
Import ListNotations.
From RKNL Require Import Prelude.Sum Framework.Potential Framework.Store
     Lambda.Terms RKNL.Machine RKNL.Invariants.

(** ** Table 6 *)

Definition Φt : term -> nat := tpot 3 4 2.

Lemma Φt_var : forall x, Φt (Var x) = 2.
Proof. reflexivity. Qed.
Lemma Φt_app : forall t1 t2, Φt (App t1 t2) = 3 + Φt t1 + Φt t2.
Proof. reflexivity. Qed.
Lemma Φt_lam : forall x t, Φt (Lam x t) = 4 + Φt t.
Proof. reflexivity. Qed.

Definition Φv (v : value) : nat :=
  match v with VTerm _ => 0 | VAbs _ _ _ _ => 1 end.

Fixpoint Φs (s : stack) : nat :=
  match s with
  | [] => 0
  | FArg t _ :: s => 2 + Φs s + Φt t
  | FApp _ :: s => 1 + Φs s
  | FLam _ :: s => 1 + Φs s
  | FUpd _ :: s => 1 + Φs s
  end.

(** Contribution of one location to the store potential: a thunk
    [(t, e)%] counts [Φt t], a placeholder [⊥%] for [(λx.t, e)] counts
    [2 + Φt t], a memoized value counts [0]; and locations whose
    update frame is on the stack count [0]. *)
Definition contrib (s : stack) (l : loc) (a : storable) : nat :=
  if upd_in l s then 0 else
  match a with
  | SThunk t _ => Φt t
  | SAbs _ t _ => 2 + Φt t
  | SDone _ => 0
  end.

Definition Φσ (s : stack) (σ : sstore) : nat :=
  sum_upto (st_next σ) (fun l => contrib s l (st_get σ l)).

Definition Φk (k : conf) : nat :=
  match k with
  | CEval t _ s σ => Φt t + Φs s + Φσ s σ
  | CApply v s σ => Φv v + Φs s + Φσ s σ
  end.

Lemma Φk_load : forall t0, Φk (load t0) = Φt t0.
Proof. intros; cbn [Φk load Φs Φσ sum_upto st_next empty]; lia. Qed.

(** ** Store-potential lemmas *)

Lemma upd_in_cons_nonupd : forall l f s,
  (forall l', f <> FUpd l') -> upd_in l (f :: s) = upd_in l s.
Proof.
  intros l f s Hf; unfold upd_in; simpl; destruct f; auto.
  exfalso; eapply Hf; eauto.
Qed.

Lemma upd_in_cons_upd : forall l l' s,
  upd_in l (FUpd l' :: s) = (Nat.eqb l l' || upd_in l s)%bool.
Proof. reflexivity. Qed.

Lemma Φσ_push_nonupd : forall f s σ,
  (forall l', f <> FUpd l') -> Φσ (f :: s) σ = Φσ s σ.
Proof.
  intros f s σ Hf; unfold Φσ; apply sum_upto_ext; intros l _.
  unfold contrib; rewrite upd_in_cons_nonupd; auto.
Qed.

Lemma Φσ_alloc : forall s σ a,
  upd_in (st_next σ) s = false ->
  Φσ s (alloc σ a) = Φσ s σ + contrib s (st_next σ) a.
Proof.
  intros s σ a Hu; unfold Φσ; rewrite next_alloc, sum_upto_S, get_alloc_eq.
  f_equal. apply sum_upto_ext; intros l Hl; rewrite get_alloc_lt; auto.
Qed.

Lemma contrib_abs : forall s l x t e,
  upd_in l s = false -> contrib s l (SAbs x t e) = 2 + Φt t.
Proof. intros; unfold contrib; rewrite H; reflexivity. Qed.

Lemma contrib_thunk : forall s l t e,
  upd_in l s = false -> contrib s l (SThunk t e) = Φt t.
Proof. intros; unfold contrib; rewrite H; reflexivity. Qed.

Lemma contrib_done : forall s l v, contrib s l (SDone v) = 0.
Proof. intros; unfold contrib; destruct (upd_in l s); reflexivity. Qed.

Lemma contrib_upd_self : forall l s a, contrib (FUpd l :: s) l a = 0.
Proof. intros; unfold contrib; rewrite upd_in_cons_upd, Nat.eqb_refl; reflexivity. Qed.

Lemma contrib_upd_other : forall l j s a,
  j <> l -> contrib (FUpd l :: s) j a = contrib s j a.
Proof.
  intros l j s a Hj; unfold contrib; rewrite upd_in_cons_upd.
  rewrite (proj2 (Nat.eqb_neq j l) Hj); auto.
Qed.

(** Pushing [ℓ := □] removes the contribution of [ℓ] (Table 6's side
    condition [ℓ := □ ∉ s]). *)
Lemma Φσ_push_upd : forall l s σ,
  upd_in l s = false -> l < st_next σ ->
  Φσ (FUpd l :: s) σ + contrib s l (st_get σ l) = Φσ s σ.
Proof.
  intros l s σ Hu Hl; unfold Φσ.
  rewrite (sum_upto_update (st_next σ)
             (fun l' => contrib (FUpd l :: s) l' (st_get σ l'))
             (fun l' => contrib s l' (st_get σ l')) l Hl).
  - rewrite contrib_upd_self; lia.
  - intros j _ Hj; apply contrib_upd_other; auto.
Qed.

(** Popping [ℓ := □] and memoizing keeps the store potential. *)
Lemma Φσ_set_pop : forall l s σ v,
  l < st_next σ ->
  Φσ s (set σ l (SDone v)) = Φσ (FUpd l :: s) σ.
Proof.
  intros l s σ v Hl; unfold Φσ; rewrite next_set; apply sum_upto_ext.
  intros j Hj.
  destruct (Nat.eq_dec j l) as [-> | Hne].
  - rewrite get_set_eq, contrib_upd_self. unfold contrib; destruct (upd_in l s); auto.
  - rewrite get_set_neq by auto. rewrite contrib_upd_other; auto.
Qed.

Lemma upd_in_fresh : forall k,
  wf_conf k -> upd_in (st_next (conf_store k)) (conf_stack k) = false.
Proof.
  intros k Hwf; apply upd_in_false; intros Hin.
  apply (wf_conf_upd _ _ Hwf) in Hin; lia.
Qed.

Lemma Φv_le_1 : forall v, Φv v <= 1.
Proof. destruct v; simpl; lia. Qed.

(** ** Lemma 5.11 (decrease) *)

Lemma decrease : forall t0 r k k',
  Inv t0 k -> step r k k' -> is_beta r = false -> Φk k' < Φk k.
Proof.
  intros t0 r k k' [Hwf [Hac [HFI [Hsh [Hann [Henv Hsub]]]]]] Hst Hb.
  inversion Hst; subst; clear Hst; simpl in Hb; try discriminate; cbn [Φk].
  - (* (1) *)
    rewrite Φσ_push_nonupd by discriminate. rewrite Φt_app. cbn [Φs Φv]. lia.
  - (* (2) *)
    rewrite Φσ_alloc by (apply (upd_in_fresh _ Hwf)).
    rewrite contrib_abs by (apply (upd_in_fresh _ Hwf)). rewrite Φt_lam. cbn [Φv]. lia.
  - (* (3) *)
    assert (Hu : upd_in l s = false) by (eapply no_black_hole_3; eauto).
    assert (Hl : l < st_next σ)
      by (apply (wf_conf_focus _ l Hwf); simpl; eapply lookup_in; eauto).
    pose proof (Φσ_push_upd l s σ Hu Hl) as HP.
    rewrite H0, contrib_thunk in HP by auto.
    rewrite Φt_var. cbn [Φs Φv]. lia.
  - (* (4) memoized *)
    pose proof (Φv_le_1 v). rewrite Φt_var. lia.
  - (* (4) free variable *)
    rewrite Φt_var. simpl. lia.
  - (* (5) *)
    assert (Hl : l < st_next σ) by (apply (wf_conf_upd _ l Hwf); simpl; auto).
    rewrite (Φσ_set_pop l s σ v Hl). cbn [Φs Φv]. lia.
  - (* (7) *)
    destruct (annot_focus_abs _ _ _ _ _ _ _ _ _ Hann H) as [-> [-> ->]].
    assert (Hu : upd_in l s = false) by (eapply no_black_hole_7; eauto).
    assert (Hl : l < st_next σ) by (apply (wf_conf_focus _ l Hwf); simpl; auto).
    pose proof (upd_in_fresh _ Hwf) as HF; simpl conf_store in HF; simpl conf_stack in HF.
    rewrite Φσ_push_nonupd by discriminate.
    rewrite Φσ_alloc.
    2:{ rewrite upd_in_cons_upd, HF.
        rewrite (proj2 (Nat.eqb_neq (st_next σ) l)) by lia. auto. }
    pose proof (Φσ_push_upd l s σ Hu Hl) as HP.
    rewrite H, contrib_abs in HP by auto.
    rewrite contrib_done. cbn [Φs Φv]. lia.
  - (* (8) *)
    destruct Hann as [HA1 _].
    destruct (HA1 l x t e eq_refl) as [HA | [n HA]]; simpl in HA; rewrite HA in H;
      [discriminate | inversion H; subst]. cbn [Φv]. lia.
  - (* (9) *)
    rewrite Φσ_push_nonupd by discriminate. rewrite Φσ_push_nonupd by discriminate.
    cbn [Φs Φv]. lia.
  - (* (10) *)
    rewrite Φσ_push_nonupd by discriminate. cbn [Φs Φv]. lia.
  - (* (11) *)
    rewrite Φσ_push_nonupd by discriminate. cbn [Φs Φv]. lia.
Qed.

(** ** Lemma 5.12 (increase) *)

Lemma increase : forall t0 r k k',
  Inv t0 k -> step r k k' -> is_beta r = true -> Φk k' < Φk k + Φt t0.
Proof.
  intros t0 r k k' [Hwf [Hac [HFI [Hsh [Hann [Henv Hsub]]]]]] Hst Hb.
  inversion Hst; subst; clear Hst; simpl in Hb; try discriminate; cbn [Φk].
  (* (6): the applied abstraction is a subterm of the source term *)
  assert (Hlam : subterm (Lam x t) t0) by (apply (proj1 Hsub); simpl; auto).
  assert (Hle : Φt (Lam x t) <= Φt t0) by (apply tpot_subterm; auto).
  rewrite Φt_lam in Hle.
  rewrite Φσ_push_nonupd by discriminate.
  rewrite Φσ_alloc by (apply (upd_in_fresh _ Hwf)).
  rewrite contrib_thunk by (apply (upd_in_fresh _ Hwf)).
  cbn [Φs Φv]. lia.
Qed.

(** ** Theorem 5.13

    Every transition sequence [ρ] of RKNL starting from a term [t0]
    satisfies [|ρ| <= (|ρ|β + 1) · Φt(t0)], where [|ρ|β] is the number
    of (6)-transitions in [ρ]. *)

Definition nbeta (ls : list rule) : nat := ncostly is_beta ls.

Theorem rknl_potential_bound : forall t0 ls k',
  path step (load t0) ls k' ->
  length ls + Φk k' <= Φt t0 + nbeta ls * Φt t0.
Proof.
  intros t0 ls k' HP.
  rewrite <- (Φk_load t0) at 1.
  apply (potential_bound conf rule step (Inv t0) (Inv_step t0) is_beta Φk (Φt t0)
           (decrease t0) (increase t0) (load t0) ls k' (Inv_load t0) HP).
Qed.

Theorem rknl_bilinear : forall t0 ls k',
  path step (load t0) ls k' ->
  length ls <= (nbeta ls + 1) * Φt t0.
Proof.
  intros t0 ls k' HP.
  apply (potential_bound_init conf rule step (Inv t0) (Inv_step t0) is_beta Φk (Φt t0)
           (decrease t0) (increase t0) (load t0) ls k' (Inv_load t0)); auto.
  rewrite Φk_load; auto.
Qed.

(** [Φt t <= 4·|t|], so the bound is bilinear in [|ρ|β] and [|t0|]. *)
Lemma Φt_size : forall t, Φt t <= 4 * size t.
Proof. intros; apply tpot_size; lia. Qed.

Corollary rknl_bilinear_size : forall t0 ls k',
  path step (load t0) ls k' ->
  length ls <= (nbeta ls + 1) * (4 * size t0).
Proof.
  intros t0 ls k' HP.
  pose proof (rknl_bilinear t0 ls k' HP). pose proof (Φt_size t0). nia.
Qed.

(** No silent loops (used in Lemma 5.14): a sequence without
    beta-transitions is bounded by the potential of its start. *)
Corollary rknl_no_silent_loop : forall t0 k ls k',
  Inv t0 k -> path step k ls k' -> nbeta ls = 0 -> length ls <= Φk k.
Proof.
  intros t0 k ls k' HI HP Hn.
  apply (no_silent_loop conf rule step (Inv t0) (Inv_step t0) is_beta Φk (Φt t0)
           (decrease t0) (increase t0) k ls k' HI HP Hn).
Qed.
