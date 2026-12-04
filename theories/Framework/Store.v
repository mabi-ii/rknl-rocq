(** * A generic global store with a reachability graph

    Locations are natural numbers allocated in increasing order.  The
    store is parameterized by the type [A] of storable values, a
    [default] value (contents of unallocated locations) and a function
    [locs] listing the locations that occur in a storable value.

    Besides the usual [get]/[set]/[alloc] lemmas, this file develops
    the _reachability graph_ of a store: [edge σ a b] holds when [b]
    occurs in the value stored at [a], and [reach σ] is its
    reflexive-transitive closure.  The key results are:

    - [reach_set_decomp]: a path in an updated store either avoids the
      updated location or goes through it and continues from the new
      value;
    - [reach_alloc_lt], [reach_alloc_new]: allocation of a fresh
      location does not create paths between old locations;
    - [acyclic_set], [acyclic_alloc]: acyclicity is preserved by
      allocation, and by an update whose new value does not reach the
      updated location.

    These are exactly the ingredients needed to prove that a
    call-by-need machine never "forces a thunk that is already being
    forced" (no black holes), an invariant that the RKNL paper uses
    implicitly in its complexity analysis. *)

Require Import List Arith Lia Relations.
Import ListNotations.

Definition loc := nat.

Section Store.
  Variable A : Type.
  Variable default : A.
  Variable locs : A -> list loc.

  Record store := mkStore { st_next : nat; st_get : loc -> A }.

  Definition empty : store := mkStore 0 (fun _ => default).

  Definition set (σ : store) (l : loc) (a : A) : store :=
    mkStore (st_next σ) (fun l' => if Nat.eqb l' l then a else st_get σ l').

  Definition alloc (σ : store) (a : A) : store :=
    mkStore (S (st_next σ))
            (fun l' => if Nat.eqb l' (st_next σ) then a else st_get σ l').

  (** ** Basic lemmas *)

  Lemma next_set : forall σ l a, st_next (set σ l a) = st_next σ.
  Proof. reflexivity. Qed.

  Lemma next_alloc : forall σ a, st_next (alloc σ a) = S (st_next σ).
  Proof. reflexivity. Qed.

  Lemma get_set_eq : forall σ l a, st_get (set σ l a) l = a.
  Proof. intros; simpl; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma get_set_neq : forall σ l a l',
    l' <> l -> st_get (set σ l a) l' = st_get σ l'.
  Proof.
    intros; simpl; rewrite (proj2 (Nat.eqb_neq l' l) H); reflexivity.
  Qed.

  Lemma get_alloc_eq : forall σ a, st_get (alloc σ a) (st_next σ) = a.
  Proof. intros; simpl; rewrite Nat.eqb_refl; reflexivity. Qed.

  Lemma get_alloc_neq : forall σ a l',
    l' <> st_next σ -> st_get (alloc σ a) l' = st_get σ l'.
  Proof.
    intros; simpl; rewrite (proj2 (Nat.eqb_neq l' (st_next σ)) H); reflexivity.
  Qed.

  Lemma get_alloc_lt : forall σ a l',
    l' < st_next σ -> st_get (alloc σ a) l' = st_get σ l'.
  Proof. intros; apply get_alloc_neq; lia. Qed.

  (** ** Well-scoped stores

      Allocated locations only mention allocated locations, and
      unallocated locations hold the default value. *)

  Definition wf (σ : store) : Prop :=
    (forall l, l < st_next σ ->
       forall b, In b (locs (st_get σ l)) -> b < st_next σ) /\
    (forall l, st_next σ <= l -> st_get σ l = default).

  Lemma wf_empty : wf empty.
  Proof. split; simpl; intros; [lia | reflexivity]. Qed.

  Lemma wf_set : forall σ l a,
    wf σ -> l < st_next σ ->
    (forall b, In b (locs a) -> b < st_next σ) ->
    wf (set σ l a).
  Proof.
    intros σ l a [Hwf1 Hwf2] Hl Ha; split; simpl; intros l' Hl'.
    - intros b. destruct (Nat.eq_dec l' l) as [-> | Hne].
      + rewrite Nat.eqb_refl; auto.
      + rewrite (proj2 (Nat.eqb_neq l' l) Hne); eauto.
    - rewrite (proj2 (Nat.eqb_neq l' l)) by lia. auto.
  Qed.

  Lemma wf_alloc : forall σ a,
    wf σ -> (forall b, In b (locs a) -> b < st_next σ) ->
    wf (alloc σ a).
  Proof.
    intros σ a [Hwf1 Hwf2] Ha; split; simpl; intros l' Hl'.
    - destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
      + rewrite Nat.eqb_refl; intros b Hb; apply Ha in Hb; lia.
      + rewrite (proj2 (Nat.eqb_neq l' (st_next σ)) Hne).
        intros b Hb; apply Hwf1 in Hb; lia.
    - rewrite (proj2 (Nat.eqb_neq l' (st_next σ))) by lia. apply Hwf2; lia.
  Qed.

  (** ** The reachability graph *)

  Definition edge (σ : store) (a b : loc) : Prop := In b (locs (st_get σ a)).

  Definition reach (σ : store) : loc -> loc -> Prop :=
    clos_refl_trans_1n loc (edge σ).

  Lemma reach_refl : forall σ a, reach σ a a.
  Proof. intros; constructor. Qed.

  Lemma reach_step : forall σ a b c, edge σ a b -> reach σ b c -> reach σ a c.
  Proof. intros; econstructor; eauto. Qed.

  Lemma reach_edge : forall σ a b, edge σ a b -> reach σ a b.
  Proof. intros; eapply reach_step; eauto; apply reach_refl. Qed.

  Lemma reach_trans : forall σ a b c, reach σ a b -> reach σ b c -> reach σ a c.
  Proof.
    intros σ a b c H; revert c; induction H; intros; auto.
    eapply reach_step; eauto.
  Qed.

  Lemma reach_ind_edge : forall σ a b c, reach σ a b -> edge σ b c -> reach σ a c.
  Proof.
    intros; eapply reach_trans; eauto; apply reach_edge; auto.
  Qed.

  Hypothesis locs_default : locs default = [].

  Lemma edge_lt : forall σ a b, wf σ -> edge σ a b -> a < st_next σ.
  Proof.
    intros σ a b [_ Hwf2] He.
    destruct (le_lt_dec (st_next σ) a) as [Hge | Hlt]; auto.
    unfold edge in He; rewrite Hwf2 in He by auto.
    rewrite locs_default in He; destruct He.
  Qed.

  Lemma reach_lt : forall σ a b,
    wf σ -> reach σ a b -> a < st_next σ -> b < st_next σ.
  Proof.
    intros σ a b Hwf H; induction H; intros; auto.
    apply IHclos_refl_trans_1n. eapply (proj1 Hwf); eauto.
  Qed.

  Lemma reach_unalloc : forall σ a b,
    wf σ -> st_next σ <= a -> reach σ a b -> b = a.
  Proof.
    intros σ a b Hwf Ha H. inversion H; subst; auto.
    exfalso. pose proof (edge_lt _ _ _ Hwf H0). lia.
  Qed.

  (** A path in [set σ l a] either is a path in [σ], or reaches [l]
      in [σ] and then continues from a location occurring in [a]. *)
  Lemma reach_set_decomp : forall σ l a x y,
    reach (set σ l a) x y ->
    reach σ x y \/ (reach σ x l /\ exists c, In c (locs a) /\ reach σ c y).
  Proof.
    intros σ l a x y H. unfold reach in H.
    induction H as [x | x z y Hxz Hzy IH].
    - left; apply reach_refl.
    - destruct (Nat.eq_dec x l) as [-> | Hne].
      + unfold edge in Hxz; rewrite get_set_eq in Hxz.
        right; split; [apply reach_refl |].
        destruct IH as [IH | [_ [c [Hc Hcy]]]].
        * exists z; auto.
        * exists c; auto.
      + unfold edge in Hxz; rewrite get_set_neq in Hxz by auto.
        destruct IH as [IH | [Hzl [c [Hc Hcy]]]].
        * left; eapply reach_step; eauto.
        * right; split; [eapply reach_step; eauto | exists c; auto].
  Qed.

  Lemma reach_set_weak : forall σ l a x y,
    reach (set σ l a) x y ->
    reach σ x y \/ exists c, In c (locs a) /\ reach σ c y.
  Proof.
    intros. apply reach_set_decomp in H. destruct H as [H | [_ H]]; auto.
  Qed.

  Lemma reach_alloc_lt : forall σ a x y,
    wf σ -> reach (alloc σ a) x y -> x < st_next σ -> reach σ x y.
  Proof.
    intros σ a x y Hwf H; induction H as [x | x z y Hxz Hzy IH]; intros Hx.
    - apply reach_refl.
    - unfold edge in Hxz. rewrite get_alloc_lt in Hxz by auto.
      assert (z < st_next σ) by (eapply (proj1 Hwf); eauto).
      eapply reach_step; eauto.
  Qed.

  Lemma reach_alloc_new : forall σ a y,
    wf σ -> (forall b, In b (locs a) -> b < st_next σ) ->
    reach (alloc σ a) (st_next σ) y ->
    y = st_next σ \/ exists c, In c (locs a) /\ reach σ c y.
  Proof.
    intros σ a y Hwf Ha H. inversion H; subst; auto.
    right. unfold edge in H0. rewrite get_alloc_eq in H0.
    exists y0; split; auto. eapply reach_alloc_lt; eauto.
  Qed.

  Lemma reach_alloc_old : forall σ a x y,
    wf σ -> x < st_next σ -> reach σ x y -> reach (alloc σ a) x y.
  Proof.
    intros σ a x y Hwf Hx H; revert Hx; induction H as [x | x z y Hxz Hzy IH]; intros Hx.
    - apply reach_refl.
    - assert (z < st_next σ) by (eapply (proj1 Hwf); eauto).
      eapply reach_step; eauto. unfold edge. rewrite get_alloc_lt; auto.
  Qed.

  (** ** Acyclicity *)

  Definition acyclic (σ : store) : Prop :=
    forall a b, edge σ a b -> ~ reach σ b a.

  Lemma acyclic_empty : acyclic empty.
  Proof.
    intros a b He. unfold edge in He; simpl in He; rewrite locs_default in He; destruct He.
  Qed.

  Lemma acyclic_alloc : forall σ a,
    wf σ -> (forall b, In b (locs a) -> b < st_next σ) ->
    acyclic σ -> acyclic (alloc σ a).
  Proof.
    intros σ a Hwf Ha Hac x y Hxy Hyx.
    assert (Hwf' := wf_alloc σ a Hwf Ha).
    destruct (Nat.eq_dec x (st_next σ)) as [-> | Hne].
    - unfold edge in Hxy; rewrite get_alloc_eq in Hxy.
      assert (y < st_next σ) by auto.
      apply reach_alloc_lt in Hyx; auto.
      eapply reach_lt in Hyx; eauto. lia.
    - assert (Hx : x < st_next σ).
      { pose proof (edge_lt _ _ _ Hwf' Hxy). simpl in *. lia. }
      unfold edge in Hxy; rewrite get_alloc_lt in Hxy by auto.
      assert (y < st_next σ) by (eapply (proj1 Hwf); eauto).
      apply reach_alloc_lt in Hyx; auto.
      eapply Hac; eauto.
  Qed.

  Lemma acyclic_set : forall σ l a,
    wf σ -> l < st_next σ -> acyclic σ ->
    (forall c, In c (locs a) -> ~ reach σ c l) ->
    acyclic (set σ l a).
  Proof.
    intros σ l a Hwf Hl Hac Ha x y Hxy Hyx.
    destruct (Nat.eq_dec x l) as [-> | Hne].
    - unfold edge in Hxy; rewrite get_set_eq in Hxy.
      apply reach_set_decomp in Hyx.
      destruct Hyx as [Hyx | [Hyl _]]; eapply Ha; eauto.
    - unfold edge in Hxy; rewrite get_set_neq in Hxy by auto.
      apply reach_set_decomp in Hyx.
      destruct Hyx as [Hyx | [Hyl [c [Hc Hcx]]]].
      + eapply Hac; eauto.
      + eapply Ha; eauto.
        eapply reach_trans; eauto.
        eapply reach_step; eauto.
  Qed.

End Store.

Arguments mkStore {A}.
Arguments st_next {A}.
Arguments st_get {A}.
Arguments empty {A}.
Arguments set {A}.
Arguments alloc {A}.
Arguments wf {A}.
Arguments edge {A}.
Arguments reach {A}.
Arguments acyclic {A}.
