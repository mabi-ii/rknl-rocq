(** * Invariants of reachable RKNL configurations

    The complexity analysis of Section 5.4 silently relies on several
    properties of reachable configurations.  They are stated and
    proved here, and packaged as [Inv t0].

    - [wf_conf]:   every location occurring in the configuration is
                   allocated, and the store is well scoped;
    - [sacyclic]:  the reachability graph of the store is acyclic;
    - [frame_inv]: a location [ℓ] whose update frame [ℓ := □] is on the
                   stack is not reachable from the focus nor from the
                   frames above that update frame.  Together with
                   acyclicity this gives the "no black hole" property:
                   the machine never forces a thunk (transition (3)) or
                   normalizes an abstraction (transition (7)) whose
                   update frame is already on the stack.  Lemma 5.11,
                   cases (3) and (7), needs exactly this
                   ([ℓ := □ ∉ s] in Table 6);
    - [annot_inv]: an annotated abstraction [ℓ := (λx.t, e)] agrees
                   with the placeholder stored at [ℓ] (or [ℓ] already
                   holds a memoized value);
    - [env_inv]:   environments only point to thunks or memoized
                   values (never to abstraction placeholders); used for
                   progress;
    - [sub_inv t0]: every term inside a closure is a subterm of the
                   initial term [t0] (the justification of Lemma 5.12,
                   which the paper attributes to Table 5). *)

Require Import List Arith Lia.
Import ListNotations.
From RKNL Require Import Lambda.Terms Framework.Store RKNL.Machine.

(** Specializations of the generic store theory. *)
Definition swf (σ : sstore) : Prop := wf sdefault locs_storable σ.
Definition sedge (σ : sstore) : loc -> loc -> Prop := edge locs_storable σ.
Definition sreach (σ : sstore) : loc -> loc -> Prop := reach locs_storable σ.
Definition sacyclic (σ : sstore) : Prop := acyclic locs_storable σ.

(** ** Locations occurring in configurations *)

Definition locs_frame (f : frame) : list loc :=
  match f with
  | FArg _ e => locs_env e
  | FUpd l => [l]
  | _ => []
  end.

Definition locs_stack (s : stack) : list loc := flat_map locs_frame s.

Definition locs_focus (k : conf) : list loc :=
  match k with
  | CEval _ e _ _ => locs_env e
  | CApply v _ _ => locs_value v
  end.

Definition locs_conf (k : conf) : list loc :=
  locs_focus k ++ locs_stack (conf_stack k).

Lemma locs_stack_app : forall s1 s2,
  locs_stack (s1 ++ s2) = locs_stack s1 ++ locs_stack s2.
Proof. intros; unfold locs_stack; apply flat_map_app. Qed.

Lemma locs_stack_cons : forall f s, locs_stack (f :: s) = locs_frame f ++ locs_stack s.
Proof. reflexivity. Qed.

Lemma in_locs_stack_upd : forall l s, In (FUpd l) s -> In l (locs_stack s).
Proof.
  intros l s H; unfold locs_stack; apply in_flat_map; exists (FUpd l); simpl; auto.
Qed.

(** Decomposing a non-empty stack around an update frame. *)
Lemma stack_decomp_cons : forall (f : frame) s s1 l s2,
  f :: s = s1 ++ FUpd l :: s2 ->
  (s1 = [] /\ f = FUpd l /\ s2 = s) \/
  (exists s1', s1 = f :: s1' /\ s = s1' ++ FUpd l :: s2).
Proof.
  intros f s s1 l s2 H; destruct s1 as [| f' s1']; simpl in H; inversion H; subst.
  - left; auto.
  - right; exists s1'; auto.
Qed.

(** ** The frame invariant, as a predicate on (store, focus locations, stack) *)

Definition FI (σ : sstore) (L : list loc) (s : stack) : Prop :=
  forall s1 l s2, s = s1 ++ FUpd l :: s2 ->
  forall a, In a (L ++ locs_stack s1) -> ~ sreach σ a l.

Lemma FI_reach_mono : forall σ L L' s,
  (forall a, In a L' -> exists b, In b L /\ sreach σ b a) ->
  FI σ L s -> FI σ L' s.
Proof.
  intros σ L L' s HL H s1 l s2 Hs a Ha Hr.
  rewrite in_app_iff in Ha; destruct Ha as [Ha | Ha].
  - destruct (HL a Ha) as [b [Hb Hba]].
    apply (H s1 l s2 Hs b); [rewrite in_app_iff; auto |].
    eapply reach_trans; eauto.
  - apply (H s1 l s2 Hs a); [rewrite in_app_iff; auto | auto].
Qed.

Lemma FI_sub : forall σ L L' s,
  (forall a, In a L' -> In a L) -> FI σ L s -> FI σ L' s.
Proof.
  intros; eapply FI_reach_mono; eauto.
  intros a Ha; exists a; split; auto; apply reach_refl.
Qed.

Lemma FI_nil : forall σ L, FI σ L [].
Proof.
  intros σ L s1 l s2 Hs; destruct s1; discriminate.
Qed.

Lemma FI_push : forall σ L f s,
  (forall l, f <> FUpd l) ->
  FI σ (L ++ locs_frame f) s -> FI σ L (f :: s).
Proof.
  intros σ L f s Hf H s1 l s2 Hs a Ha.
  apply stack_decomp_cons in Hs.
  destruct Hs as [[_ [Hf' _]] | [s1' [-> Hs]]].
  - exfalso; eapply Hf; eauto.
  - apply (H s1' l s2 Hs a).
    rewrite locs_stack_cons in Ha.
    repeat rewrite in_app_iff in *; tauto.
Qed.

Lemma FI_pop : forall σ L f s,
  FI σ L (f :: s) -> FI σ (L ++ locs_frame f) s.
Proof.
  intros σ L f s H s1 l s2 Hs a Ha.
  apply (H (f :: s1) l s2); [simpl; rewrite Hs; auto |].
  rewrite locs_stack_cons. repeat rewrite in_app_iff in *; tauto.
Qed.

Lemma FI_push_upd : forall σ L l s,
  FI σ L s -> FI σ [l] s ->
  (forall a, In a L -> ~ sreach σ a l) ->
  FI σ L (FUpd l :: s).
Proof.
  intros σ L l s H Hl HL s1 l' s2 Hs a Ha.
  apply stack_decomp_cons in Hs.
  destruct Hs as [[-> [Hf ->]] | [s1' [-> Hs]]].
  - inversion Hf; subst. simpl in Ha; rewrite app_nil_r in Ha; auto.
  - rewrite locs_stack_cons in Ha; simpl in Ha.
    repeat rewrite in_app_iff in Ha.
    destruct Ha as [Ha | [<- | Ha]].
    + apply (H s1' l' s2 Hs a); rewrite in_app_iff; auto.
    + apply (Hl s1' l' s2 Hs l); simpl; auto.
    + apply (H s1' l' s2 Hs a); rewrite in_app_iff; auto.
Qed.

Lemma FI_set : forall σ L l a s,
  FI σ L (FUpd l :: s) ->
  (forall c, In c (locs_storable a) -> In c L) ->
  FI (set σ l a) L s.
Proof.
  intros σ L l a s H Ha s1 l' s2 Hs x Hx Hr.
  assert (Hs' : FUpd l :: s = (FUpd l :: s1) ++ FUpd l' :: s2) by (simpl; rewrite Hs; auto).
  apply reach_set_weak in Hr.
  destruct Hr as [Hr | [c [Hc Hr]]].
  - apply (H (FUpd l :: s1) l' s2 Hs' x); auto.
    rewrite locs_stack_cons. repeat rewrite in_app_iff in *; simpl; tauto.
  - apply (H (FUpd l :: s1) l' s2 Hs' c); auto.
    rewrite in_app_iff; left; auto.
Qed.

Lemma FI_alloc : forall σ L L' a s,
  swf σ ->
  (forall x, In x L -> x < st_next σ) ->
  (forall x, In x (locs_stack s) -> x < st_next σ) ->
  FI σ L s ->
  (forall c, In c (locs_storable a) -> In c L) ->
  (forall x, In x L' -> In x L) ->
  FI (alloc σ a) (st_next σ :: L') s.
Proof.
  intros σ L L' a s Hwf HL Hs H Ha HL' s1 l s2 Hs' x Hx Hr.
  assert (Hl : l < st_next σ).
  { apply Hs. rewrite Hs', locs_stack_app, locs_stack_cons.
    repeat rewrite in_app_iff; simpl; auto. }
  assert (Hlocs : forall b, In b (locs_storable a) -> b < st_next σ) by auto.
  simpl in Hx. destruct Hx as [<- | Hx].
  - apply (reach_alloc_new _ _ _ _ _ _ Hwf Hlocs) in Hr.
    destruct Hr as [Heq | [c [Hc Hr]]]; [lia |].
    apply (H s1 l s2 Hs' c); auto. rewrite in_app_iff; auto.
  - assert (Hxlt : x < st_next σ).
    { rewrite in_app_iff in Hx; destruct Hx as [Hx | Hx]; auto.
      apply Hs. rewrite Hs', locs_stack_app. rewrite in_app_iff; auto. }
    apply (reach_alloc_lt _ _ _ _ _ _ _ Hwf) in Hr; auto.
    apply (H s1 l s2 Hs' x); auto.
    rewrite in_app_iff in *; destruct Hx; auto.
Qed.

(** ** Well-scoped configurations *)

Definition wf_conf (k : conf) : Prop :=
  swf (conf_store k) /\
  forall a, In a (locs_conf k) -> a < st_next (conf_store k).

Lemma swf_locs : forall σ l b,
  swf σ -> l < st_next σ -> In b (locs_storable (st_get σ l)) -> b < st_next σ.
Proof. intros σ l b [H _] Hl Hb; eapply H; eauto. Qed.

(** Normalizes membership in location lists (in hypotheses and goal). *)
Ltac locs_simpl :=
  unfold locs_conf, locs_focus, conf_stack, conf_store in *;
  repeat rewrite locs_stack_cons in *;
  simpl locs_frame in *; simpl locs_value in *;
  repeat rewrite in_app_iff in *;
  simpl In in *.

Ltac in_cases :=
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H
  | H : False |- _ => destruct H
  | H : ?x = ?y |- _ => first [ subst y | subst x ]
  end.

Lemma wf_conf_step : forall r k k', wf_conf k -> step r k k' -> wf_conf k'.
Proof.
  intros r k k' Hwf Hst; inversion Hst; subst; clear Hst;
    unfold wf_conf in *; simpl conf_store in *; destruct Hwf as [Hwf HL].
  - (* S1 *) split; auto. intros a Ha; locs_simpl; apply HL; locs_simpl; tauto.
  - (* S2 *) split.
    + apply wf_alloc; auto. intros b Hb; apply HL; locs_simpl; simpl in Hb; auto.
    + rewrite next_alloc. intros a Ha; locs_simpl; in_cases; try lia;
        match goal with |- ?v < S ?n => assert (v < n) by (apply HL; locs_simpl; tauto) end; lia.
  - (* S3 *) split; auto.
    assert (Hl : l < st_next σ) by (apply HL; locs_simpl; left; eapply lookup_in; eauto).
    intros a Ha; locs_simpl; in_cases;
      first [ solve [auto]
            | solve [eapply swf_locs; eauto; rewrite H0; simpl; auto]
            | solve [apply HL; locs_simpl; tauto] ].
  - (* S4a *) split; auto.
    assert (Hl : l < st_next σ) by (apply HL; locs_simpl; left; eapply lookup_in; eauto).
    intros a Ha; locs_simpl; in_cases;
      first [ solve [eapply swf_locs; eauto; rewrite H0; simpl; auto]
            | solve [apply HL; locs_simpl; tauto] ].
  - (* S4b *) split; auto. intros a Ha; locs_simpl; in_cases; apply HL; locs_simpl; tauto.
  - (* S5 *) split.
    + apply wf_set; auto.
      * apply HL; locs_simpl; auto.
      * intros b Hb; apply HL; locs_simpl; auto.
    + rewrite next_set. intros a Ha; apply HL; locs_simpl; tauto.
  - (* S6 *) split.
    + apply wf_alloc; auto. intros b Hb; apply HL; locs_simpl; simpl in Hb; tauto.
    + rewrite next_alloc. intros a Ha; locs_simpl; in_cases; try lia;
        match goal with |- ?v < S ?n => assert (v < n) by (apply HL; locs_simpl; tauto) end; lia.
  - (* S7 *) split.
    + apply wf_alloc; auto. intros b [].
    + rewrite next_alloc. intros a Ha; locs_simpl; in_cases; try lia;
        match goal with |- ?v < S ?n => assert (v < n) by (apply HL; locs_simpl; tauto) end; lia.
  - (* S8 *) split; auto.
    assert (Hl : l < st_next σ) by (apply HL; locs_simpl; auto).
    intros a Ha; locs_simpl; in_cases;
      first [ solve [eapply swf_locs; eauto; rewrite H; simpl; auto]
            | solve [apply HL; locs_simpl; tauto] ].
  - (* S9 *) split; auto.
  - (* S10 *) split; auto.
  - (* S11 *) split; auto.
Qed.

Lemma wf_conf_load : forall t, wf_conf (load t).
Proof.
  intros t; split; simpl.
  - apply wf_empty.
  - intros a [].
Qed.

Lemma wf_conf_focus : forall k a, wf_conf k -> In a (locs_focus k) -> a < st_next (conf_store k).
Proof. intros k a [_ H] Ha; apply H; unfold locs_conf; rewrite in_app_iff; auto. Qed.

Lemma wf_conf_stack : forall k a, wf_conf k -> In a (locs_stack (conf_stack k)) -> a < st_next (conf_store k).
Proof. intros k a [_ H] Ha; apply H; unfold locs_conf; rewrite in_app_iff; auto. Qed.

Lemma wf_conf_upd : forall k l, wf_conf k -> In (FUpd l) (conf_stack k) -> l < st_next (conf_store k).
Proof. intros; eapply wf_conf_stack; eauto; apply in_locs_stack_upd; auto. Qed.

(** ** Acyclicity of the store *)

Definition frame_inv (k : conf) : Prop :=
  FI (conf_store k) (locs_focus k) (conf_stack k).

Lemma acyclic_step : forall r k k',
  wf_conf k -> frame_inv k -> sacyclic (conf_store k) -> step r k k' -> sacyclic (conf_store k').
Proof.
  intros r k k' Hwf HFI Hac Hst; inversion Hst; subst; clear Hst; simpl conf_store in *; auto.
  - (* S2 *) apply (acyclic_alloc _ sdefault _ locs_sdefault); auto; [apply Hwf |].
    intros b Hb; apply (wf_conf_focus _ b Hwf); simpl; auto.
  - (* S5 *) apply (acyclic_set _ sdefault _); auto; [apply Hwf | apply (wf_conf_upd _ l Hwf); simpl; auto |].
    intros c Hc; apply (HFI [] l s eq_refl c); simpl; rewrite app_nil_r; auto.
  - (* S6 *) apply (acyclic_alloc _ sdefault _ locs_sdefault); auto; [apply Hwf |].
    intros b Hb; apply (wf_conf_stack _ b Hwf); simpl; rewrite in_app_iff; auto.
  - (* S7 *) apply (acyclic_alloc _ sdefault _ locs_sdefault); auto; [apply Hwf |].
    intros b [].
Qed.

Lemma acyclic_load : forall t, sacyclic (conf_store (load t)).
Proof. intros; apply acyclic_empty; apply locs_sdefault. Qed.

(** ** A lightweight stack-shape invariant (cf. Lemma 5.4)

    For an update frame [ℓ := □] whose location holds a placeholder
    (i.e. it was pushed by (7)), the frames above it end with the
    [λx̌.□] frame pushed by the same transition, or that frame has just
    been popped by (11) and the focus is a term.  Moreover an update
    frame never sits on the stack after its location has been
    memoized.  These two facts are what makes the value memoized at an
    abstraction location a _term_ (with potential [0]), which the
    proof of Lemma 5.11, case (8), relies on. *)

Definition ends_with_lam (s1 : stack) : Prop :=
  exists s1' x, s1 = s1' ++ [FLam x].

Lemma ends_with_lam_cons : forall f s1,
  ends_with_lam (f :: s1) ->
  (s1 = [] /\ exists x, f = FLam x) \/ ends_with_lam s1.
Proof.
  intros f s1 [s1' [x H]]; destruct s1' as [| f' s1'']; simpl in H; inversion H; subst.
  - left; split; auto; exists x; auto.
  - right; exists s1'', x; auto.
Qed.

Lemma ends_with_lam_app : forall f s1, ends_with_lam s1 -> ends_with_lam (f :: s1).
Proof. intros f s1 [s1' [x ->]]; exists (f :: s1'), x; auto. Qed.

Definition focus_value (k : conf) : option value :=
  match k with CEval _ _ _ _ => None | CApply v _ _ => Some v end.

Definition shape_inv (k : conf) : Prop :=
  forall s1 l s2, conf_stack k = s1 ++ FUpd l :: s2 ->
    (forall v, st_get (conf_store k) l <> SDone v) /\
    (forall x t e, st_get (conf_store k) l = SAbs x t e ->
       ends_with_lam s1 \/ (s1 = [] /\ exists n, focus_value k = Some (VTerm n))).

(** The frame invariant implies that update frames are unique. *)
Lemma FI_no_dup : forall σ L l s, FI σ L (FUpd l :: s) -> ~ In (FUpd l) s.
Proof.
  intros σ L l s H Hin.
  apply in_split in Hin; destruct Hin as [s1 [s2 ->]].
  apply (H (FUpd l :: s1) l s2 eq_refl l); [| apply reach_refl].
  rewrite in_app_iff, locs_stack_cons; simpl; auto.
Qed.

Lemma shape_inv_step : forall r k k',
  wf_conf k -> frame_inv k -> shape_inv k -> step r k k' -> shape_inv k'.
Proof.
  intros r k k' Hwf HFI HS Hst; inversion Hst; subst; clear Hst;
    unfold shape_inv in *; unfold frame_inv in HFI;
    simpl conf_stack in *; simpl conf_store in *; simpl focus_value in *;
    intros s1 l' s2 Hs.
  - (* S1 *) apply stack_decomp_cons in Hs; destruct Hs as [[_ [Hf _]] | [s1' [-> Hs]]]; [discriminate |].
    destruct (HS s1' l' s2 Hs) as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [_ [n Hn]]]; [left; apply ends_with_lam_app; auto | discriminate].
  - (* S2 *)
    assert (Hl : l' < st_next σ) by (apply (wf_conf_upd _ l' Hwf); simpl; rewrite Hs, in_app_iff; simpl; auto).
    destruct (HS s1 l' s2 Hs) as [H1 H2]; rewrite get_alloc_lt by auto; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [_ [n Hn]]]; [left; auto | discriminate].
  - (* S3 *) apply stack_decomp_cons in Hs; destruct Hs as [[-> [Hf ->]] | [s1' [-> Hs]]].
    + inversion Hf; subst; split; [intros v; rewrite H0; discriminate | intros x' t' e'; rewrite H0; discriminate].
    + destruct (HS s1' l' s2 Hs) as [H1 H2]; split; auto.
      intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [_ [n Hn]]]; [left; apply ends_with_lam_app; auto | discriminate].
  - (* S4a *) destruct (HS s1 l' s2 Hs) as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [_ [n Hn]]]; [left; auto | discriminate].
  - (* S4b *) destruct (HS s1 l' s2 Hs) as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [_ [n Hn]]]; [left; auto | discriminate].
  - (* S5 *)
    assert (Hne : l' <> l).
    { intros ->. apply (FI_no_dup _ _ _ _ HFI). rewrite Hs, in_app_iff; simpl; auto. }
    assert (Hs' : FUpd l :: s = (FUpd l :: s1) ++ FUpd l' :: s2) by (simpl; rewrite Hs; auto).
    destruct (HS (FUpd l :: s1) l' s2 Hs') as [H1 H2].
    rewrite get_set_neq by auto; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [Habs _]]; [| discriminate].
    apply ends_with_lam_cons in Hh; destruct Hh as [[_ [x'' Hx]] | H]; [discriminate | left; auto].
  - (* S6 *)
    assert (Hl : l' < st_next σ) by (apply (wf_conf_upd _ l' Hwf); simpl; rewrite Hs, in_app_iff; simpl; auto).
    assert (Hs' : FArg t2 e2 :: s = (FArg t2 e2 :: s1) ++ FUpd l' :: s2) by (simpl; rewrite Hs; auto).
    destruct (HS (FArg t2 e2 :: s1) l' s2 Hs') as [H1 H2].
    rewrite get_alloc_lt by auto; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [Habs _]]; [| discriminate].
    apply ends_with_lam_cons in Hh; destruct Hh as [[_ [x'' Hx]] | H]; [discriminate | left; auto].
  - (* S7 *)
    assert (Hl : l < st_next σ) by (apply (wf_conf_focus _ l Hwf); simpl; auto).
    apply stack_decomp_cons in Hs; destruct Hs as [[_ [Hf _]] | [s1' [-> Hs]]]; [discriminate |].
    apply stack_decomp_cons in Hs; destruct Hs as [[-> [Hf ->]] | [s1'' [-> Hs]]].
    + inversion Hf; subst. rewrite get_alloc_lt by auto; split; [intros v; rewrite H; discriminate |].
      intros; left; exists [], x'; auto.
    + assert (Hl' : l' < st_next σ) by (apply (wf_conf_upd _ l' Hwf); simpl; rewrite Hs, in_app_iff; simpl; auto).
      destruct (HS s1'' l' s2 Hs) as [H1 H2'].
      rewrite get_alloc_lt by auto; split; auto.
      intros x'' t'' e'' Hget; destruct (H2' x'' t'' e'' Hget) as [Hh | [_ [n Hn]]]; [| discriminate].
      left; apply ends_with_lam_app; apply ends_with_lam_app; auto.
  - (* S8 *) destruct (HS s1 l' s2 Hs) as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [_ [n Hn]]]; [left; auto | discriminate].
  - (* S9 *) apply stack_decomp_cons in Hs; destruct Hs as [[_ [Hf _]] | [s1' [-> Hs]]]; [discriminate |].
    assert (Hs' : FArg t2 e2 :: s = (FArg t2 e2 :: s1') ++ FUpd l' :: s2) by (simpl; rewrite Hs; auto).
    destruct (HS (FArg t2 e2 :: s1') l' s2 Hs') as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [Habs _]]; [| discriminate].
    apply ends_with_lam_cons in Hh; destruct Hh as [[_ [x'' Hx]] | H]; [discriminate | left; apply ends_with_lam_app; auto].
  - (* S10 *)
    assert (Hs' : FApp t1 :: s = (FApp t1 :: s1) ++ FUpd l' :: s2) by (simpl; rewrite Hs; auto).
    destruct (HS (FApp t1 :: s1) l' s2 Hs') as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [Habs _]]; [| discriminate].
    apply ends_with_lam_cons in Hh; destruct Hh as [[_ [x'' Hx]] | H]; [discriminate | left; auto].
  - (* S11 *)
    assert (Hs' : FLam x :: s = (FLam x :: s1) ++ FUpd l' :: s2) by (simpl; rewrite Hs; auto).
    destruct (HS (FLam x :: s1) l' s2 Hs') as [H1 H2]; split; auto.
    intros x' t' e' Hget; destruct (H2 x' t' e' Hget) as [Hh | [Habs _]]; [| discriminate].
    apply ends_with_lam_cons in Hh; destruct Hh as [[-> _] | H]; [right; split; auto; exists (Lam x t); auto | left; auto].
Qed.

Lemma shape_inv_load : forall t, shape_inv (load t).
Proof. intros t s1 l s2 Hs; destruct s1; discriminate. Qed.

(** ** Annotation consistency

    An annotated abstraction [ℓ := (λx.t, e)] occurring in the focus or
    in the store agrees with the placeholder at [ℓ], unless [ℓ] already
    holds a memoized value. *)

Definition abs_ok (σ : sstore) (l : loc) (x : var) (t : term) (e : env) : Prop :=
  st_get σ l = SAbs x t e \/ exists n, st_get σ l = SDone (VTerm n).

Definition annot_inv (k : conf) : Prop :=
  (forall l x t e, focus_value k = Some (VAbs l x t e) ->
     abs_ok (conf_store k) l x t e) /\
  (forall l' l x t e, l' < st_next (conf_store k) ->
     st_get (conf_store k) l' = SDone (VAbs l x t e) ->
     abs_ok (conf_store k) l x t e).

Lemma abs_ok_alloc : forall σ a l x t e,
  l < st_next σ -> abs_ok σ l x t e -> abs_ok (alloc σ a) l x t e.
Proof.
  intros σ a l x t e Hl H; unfold abs_ok in *; rewrite get_alloc_lt; auto.
Qed.

Lemma abs_ok_set_done : forall σ l0 v l x t e,
  abs_ok σ l x t e ->
  (l = l0 -> exists n, v = VTerm n) ->
  abs_ok (set σ l0 (SDone v)) l x t e.
Proof.
  intros σ l0 v l x t e H Hv; unfold abs_ok in *.
  destruct (Nat.eq_dec l l0) as [-> | Hne].
  - destruct (Hv eq_refl) as [n ->]; right; exists n; apply get_set_eq.
  - rewrite get_set_neq; auto.
Qed.

Lemma annot_step : forall r k k',
  wf_conf k -> shape_inv k -> annot_inv k -> step r k k' -> annot_inv k'.
Proof.
  intros r k k' Hwf HS [HA1 HA2] Hst; inversion Hst; subst; clear Hst;
    unfold annot_inv; simpl focus_value in *; simpl conf_store in *; split;
    try (intros; discriminate).
  - (* S1 *) auto.
  - (* S2 focus *) intros l0 x0 t0 e0 Heq; inversion Heq; subst.
    left; apply get_alloc_eq.
  - (* S2 store *) intros l' l0 x0 t0 e0 Hl' Hget. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in Hget; discriminate.
    + rewrite get_alloc_lt in Hget by lia.
      apply abs_ok_alloc; [| eapply HA2; eauto; lia].
      apply (swf_locs σ l' l0); [apply Hwf | lia |]. rewrite Hget; simpl; auto.
  - (* S3 *) auto.
  - (* S4a focus *) intros l0 x0 t0 e0 Heq; inversion Heq; subst.
    apply (HA2 l); auto.
    apply (wf_conf_focus _ l Hwf); simpl; eapply lookup_in; eauto.
  - (* S4a store *) auto.
  - (* S4b store *) auto.
  - (* S5 focus *) intros l0 x0 t0 e0 Heq; inversion Heq; subst.
    apply abs_ok_set_done; auto. intros ->.
    destruct (HS [] l s eq_refl) as [HS1 HS2].
    destruct (HA1 l x0 t0 e0 eq_refl) as [HA | [n HA]].
    + destruct (HS2 x0 t0 e0 HA) as [[s1' [x' Hx]] | [_ [n Hn]]]; [destruct s1'; discriminate | discriminate].
    + exfalso; eapply HS1; eauto.
  - (* S5 store *) intros l' l0 x0 t0 e0 Hl' Hget. rewrite next_set in Hl'.
    assert (Hv : l0 = l -> exists n, v = VTerm n).
    { intros ->.
      destruct (HS [] l s eq_refl) as [HS1 HS2].
      assert (HA : abs_ok σ l x0 t0 e0).
      { destruct (Nat.eq_dec l' l) as [-> | Hne].
        - rewrite get_set_eq in Hget; inversion Hget; subst; apply (HA1 l x0 t0 e0 eq_refl).
        - rewrite get_set_neq in Hget by auto; eapply HA2; eauto. }
      destruct HA as [HA | [n HA]].
      - destruct (HS2 x0 t0 e0 HA) as [[s1' [x' Hx]] | [_ [n Hn]]]; [destruct s1'; discriminate | inversion Hn; eauto].
      - exfalso; eapply HS1; eauto. }
    destruct (Nat.eq_dec l' l) as [-> | Hne].
    + rewrite get_set_eq in Hget; inversion Hget; subst.
      apply abs_ok_set_done; auto.
    + rewrite get_set_neq in Hget by auto.
      apply abs_ok_set_done; auto; eapply HA2; eauto.
  - (* S6 store *) intros l' l0 x0 t0 e0 Hl' Hget. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in Hget; discriminate.
    + rewrite get_alloc_lt in Hget by lia.
      apply abs_ok_alloc; [| eapply HA2; eauto; lia].
      apply (swf_locs σ l' l0); [apply Hwf | lia |]. rewrite Hget; simpl; auto.
  - (* S7 store *) intros l' l0 x0 t0 e0 Hl' Hget. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in Hget; discriminate.
    + rewrite get_alloc_lt in Hget by lia.
      apply abs_ok_alloc; [| eapply HA2; eauto; lia].
      apply (swf_locs σ l' l0); [apply Hwf | lia |]. rewrite Hget; simpl; auto.
  - (* S8 focus *) intros l0 x0 t0 e0 Heq; inversion Heq; subst.
    apply (HA2 l); auto.
    apply (wf_conf_focus _ l Hwf); simpl; auto.
  - (* S8 store *) auto.
  - (* S9 *) auto.
  - (* S10 *) auto.
  - (* S11 *) auto.
Qed.

Lemma annot_load : forall t, annot_inv (load t).
Proof.
  intros t; split; simpl; intros; [discriminate | lia].
Qed.

(** The annotation on the focus determines the placeholder read by (7). *)
Lemma annot_focus_abs : forall l x t e s σ xa ta ea,
  annot_inv (CApply (VAbs l x t e) s σ) ->
  st_get σ l = SAbs xa ta ea ->
  xa = x /\ ta = t /\ ea = e.
Proof.
  intros l x t e s σ xa ta ea [HA1 _] Hget.
  destruct (HA1 l x t e eq_refl) as [H | [v H]]; simpl in H; rewrite H in Hget.
  - inversion Hget; auto.
  - discriminate.
Qed.

(** ** The frame invariant *)

Lemma frame_inv_step : forall r k k',
  wf_conf k -> sacyclic (conf_store k) -> annot_inv k -> frame_inv k ->
  step r k k' -> frame_inv k'.
Proof.
  intros r k k' Hwf Hac Hann HFI Hst.
  assert (Hwf' := wf_conf_step _ _ _ Hwf Hst).
  inversion Hst; subst; clear Hst;
    unfold frame_inv in *; simpl conf_store in *; simpl conf_stack in *;
    simpl locs_focus in *; simpl locs_value in *.
  - (* S1 *) apply FI_push; [discriminate |]. simpl locs_frame.
    apply (FI_sub _ (locs_env e)); auto.
    intros a Ha; rewrite in_app_iff in Ha; tauto.
  - (* S2 *) apply (FI_alloc σ (locs_env e) (locs_env e) (SAbs x t e) s); auto.
    + apply Hwf.
    + intros a Ha; apply (wf_conf_focus _ a Hwf); auto.
    + intros a Ha; apply (wf_conf_stack _ a Hwf); auto.
  - (* S3 *)
    assert (Hl : In l (locs_env e)) by (eapply lookup_in; eauto).
    apply FI_push_upd.
    + apply (FI_reach_mono σ (locs_env e)); auto.
      intros a Ha; exists l; split; auto.
      apply reach_edge; unfold edge; rewrite H0; simpl; auto.
    + apply (FI_sub _ (locs_env e)); auto. intros a [<- | []]; auto.
    + intros a Ha; apply (Hac l a); unfold edge; rewrite H0; simpl; auto.
  - (* S4a *)
    assert (Hl : In l (locs_env e)) by (eapply lookup_in; eauto).
    apply (FI_reach_mono σ (locs_env e)); auto.
    intros a Ha; exists l; split; auto.
    apply reach_edge; unfold edge; rewrite H0; simpl; auto.
  - (* S4b *) apply (FI_sub _ (locs_env e)); auto. intros a [].
  - (* S5 *) apply FI_set; auto.
  - (* S6 *)
    apply FI_pop in HFI; simpl locs_frame in HFI.
    apply (FI_alloc σ ((l :: locs_env e) ++ locs_env e2) (locs_env e) (SThunk t2 e2) s); auto.
    + apply Hwf.
    + intros a Ha; rewrite in_app_iff in Ha; destruct Ha as [Ha | Ha].
      * apply (wf_conf_focus _ a Hwf); auto.
      * apply (wf_conf_stack _ a Hwf); simpl; rewrite in_app_iff; auto.
    + intros a Ha; apply (wf_conf_stack _ a Hwf); simpl; rewrite in_app_iff; auto.
    + intros c Hc; rewrite in_app_iff; simpl in Hc; auto.
    + intros a Ha; rewrite in_app_iff; simpl; auto.
  - (* S7 *)
    destruct (annot_focus_abs _ _ _ _ _ _ _ _ _ Hann H) as [-> [-> ->]].
    assert (Hl : l < st_next σ) by (apply (wf_conf_focus _ l Hwf); simpl; auto).
    assert (Hloc : forall b, In b (locs_env e) -> b < st_next σ)
      by (intros b Hb; apply (wf_conf_focus _ b Hwf); simpl; auto).
    assert (Hstk : forall b, In b (locs_stack s) -> b < st_next σ)
      by (intros b Hb; apply (wf_conf_stack _ b Hwf); auto).
    apply FI_push; [discriminate |]. simpl locs_frame. rewrite app_nil_r.
    apply FI_push_upd.
    + apply (FI_alloc σ (l :: locs_env e) (locs_env e) (SDone (VTerm (Var x'))) s); auto.
      * apply Hwf.
      * intros a [<- | Ha]; auto.
      * intros c [].
      * intros a Ha; simpl; auto.
    + apply (FI_sub _ (st_next σ :: [l])); [intros a [<- | []]; simpl; auto |].
      apply (FI_alloc σ (l :: locs_env e) [l] (SDone (VTerm (Var x'))) s); auto.
      * apply Hwf.
      * intros a [<- | Ha]; auto.
      * intros c [].
      * intros a [<- | []]; simpl; auto.
    + intros a [<- | Ha] Hr.
      * apply (reach_alloc_new _ sdefault _ _ _ _) in Hr; [| apply Hwf | intros b []].
        destruct Hr as [Heq | [c [[] _]]]; lia.
      * apply (reach_alloc_lt _ sdefault _ _ _ _ _) in Hr; [| apply Hwf | auto].
        apply (Hac l a); auto. unfold edge; rewrite H; simpl; auto.
  - (* S8 *)
    apply (FI_reach_mono σ (l :: locs_env e)); auto.
    intros a Ha; exists l; split; simpl; auto.
    apply reach_edge; unfold edge; rewrite H; simpl; auto.
  - (* S9 *)
    apply FI_pop in HFI; simpl locs_frame in HFI.
    apply FI_push; [discriminate |]. simpl locs_frame.
    apply (FI_sub _ ([] ++ locs_env e2)); auto.
    intros a Ha; rewrite app_nil_r in Ha; simpl; auto.
  - (* S10 *)
    apply FI_pop in HFI; simpl locs_frame in HFI.
    apply (FI_sub _ ([] ++ [])); auto.
  - (* S11 *)
    apply FI_pop in HFI; simpl locs_frame in HFI.
    apply (FI_sub _ ([] ++ [])); auto.
Qed.

Lemma frame_inv_load : forall t, frame_inv (load t).
Proof. intros t; unfold frame_inv; simpl; apply FI_nil. Qed.

(** ** Environments point to thunks or memoized values

    (Never to abstraction placeholders.  Needed for progress: in a
    [▽]-configuration on a variable, one of (3), (4) applies.) *)

Definition env_loc_ok (σ : sstore) (l : loc) : Prop :=
  (exists t e, st_get σ l = SThunk t e) \/ (exists v, st_get σ l = SDone v).

Definition env_ok (σ : sstore) (e : env) : Prop :=
  forall l, In l (locs_env e) -> env_loc_ok σ l.

Definition envs_value (v : value) : list env :=
  match v with VTerm _ => [] | VAbs _ _ _ e => [e] end.

Definition envs_storable (a : storable) : list env :=
  match a with SAbs _ _ e => [e] | SThunk _ e => [e] | SDone v => envs_value v end.

Definition envs_frame (f : frame) : list env :=
  match f with FArg _ e => [e] | _ => [] end.

Definition envs_focus (k : conf) : list env :=
  match k with CEval _ e _ _ => [e] | CApply v _ _ => envs_value v end.

Definition envs_conf (k : conf) : list env :=
  envs_focus k ++ flat_map envs_frame (conf_stack k).

Definition env_inv (k : conf) : Prop :=
  (forall e, In e (envs_conf k) -> env_ok (conf_store k) e) /\
  (forall l', l' < st_next (conf_store k) ->
     forall e, In e (envs_storable (st_get (conf_store k) l')) -> env_ok (conf_store k) e).

Lemma env_loc_ok_alloc : forall σ a l,
  l < st_next σ -> env_loc_ok σ l -> env_loc_ok (alloc σ a) l.
Proof. intros σ a l Hl H; unfold env_loc_ok in *; rewrite get_alloc_lt; auto. Qed.

Lemma env_loc_ok_set_done : forall σ l0 v l,
  env_loc_ok σ l -> env_loc_ok (set σ l0 (SDone v)) l.
Proof.
  intros σ l0 v l H; unfold env_loc_ok in *.
  destruct (Nat.eq_dec l l0) as [-> | Hne].
  - right; exists v; apply get_set_eq.
  - rewrite get_set_neq; auto.
Qed.

Lemma env_ok_alloc : forall σ a e,
  (forall l, In l (locs_env e) -> l < st_next σ) ->
  env_ok σ e -> env_ok (alloc σ a) e.
Proof. intros σ a e Hlt H l Hl; apply env_loc_ok_alloc; auto. Qed.

Lemma env_ok_set_done : forall σ l0 v e,
  env_ok σ e -> env_ok (set σ l0 (SDone v)) e.
Proof. intros σ l0 v e H l Hl; apply env_loc_ok_set_done; auto. Qed.

Ltac envs_simpl :=
  unfold envs_conf, envs_focus, conf_stack, conf_store in *;
  simpl flat_map in *; simpl envs_frame in *; simpl envs_value in *;
  repeat rewrite in_app_iff in *; simpl In in *.

Lemma envs_conf_locs : forall k e l,
  In e (envs_conf k) -> In l (locs_env e) -> In l (locs_conf k).
Proof.
  assert (Hstk : forall s e l, In e (flat_map envs_frame s) -> In l (locs_env e) -> In l (locs_stack s)).
  { intros s e l He Hl; unfold locs_stack; apply in_flat_map.
    apply in_flat_map in He; destruct He as [f [Hf Hef]].
    exists f; split; auto.
    destruct f; simpl in *; try contradiction; destruct Hef as [<- | []]; auto. }
  intros [t e0 s σ | v s σ] e l He Hl; unfold envs_conf, locs_conf in *; simpl in *;
    rewrite in_app_iff in *.
  - destruct He as [<- | He]; [left; auto | right; eauto].
  - destruct He as [He | He]; [left | right; eauto].
    destruct v; simpl in *; [contradiction | destruct He as [<- | []]; right; auto].
Qed.

Lemma envs_storable_locs : forall a e l,
  In e (envs_storable a) -> In l (locs_env e) -> In l (locs_storable a).
Proof.
  intros a e l He Hl; destruct a; simpl in *; try (destruct He as [<- | []]; auto).
  destruct v; simpl in *; [contradiction | destruct He as [<- | []]; right; auto].
Qed.

(** Transport of [env_ok] for an environment of the configuration
    through an allocation. *)
Lemma env_ok_conf_alloc : forall k a e,
  wf_conf k -> In e (envs_conf k) -> env_ok (conf_store k) e ->
  env_ok (alloc (conf_store k) a) e.
Proof.
  intros k a e Hwf He H; apply env_ok_alloc; auto.
  intros l Hl; apply (proj2 Hwf); eapply envs_conf_locs; eauto.
Qed.

(** ... and for an environment stored at an allocated location. *)
Lemma env_ok_store_alloc : forall σ a l' e,
  swf σ -> l' < st_next σ -> In e (envs_storable (st_get σ l')) ->
  env_ok σ e -> env_ok (alloc σ a) e.
Proof.
  intros σ a l' e Hwf Hl' He H; apply env_ok_alloc; auto.
  intros l Hl; apply (swf_locs σ l'); auto; eapply envs_storable_locs; eauto.
Qed.

Lemma env_inv_step : forall r k k',
  wf_conf k -> env_inv k -> step r k k' -> env_inv k'.
Proof.
  intros r k k' Hwf [HE1 HE2] Hst; inversion Hst; subst; clear Hst;
    unfold env_inv; simpl conf_store in *; split.
  - (* S1 *) intros e' He'; apply HE1; envs_simpl; tauto.
  - auto.
  - (* S2 *) intros e' He'.
    assert (He'' : In e' (envs_conf (CEval (Lam x t) e s σ))) by (envs_simpl; tauto).
    apply (env_ok_conf_alloc (CEval (Lam x t) e s σ)); auto.
  - intros l' Hl' e' He'. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in He'; simpl in He'; destruct He' as [<- | []].
      apply (env_ok_conf_alloc (CEval (Lam x t) e s σ));
        [exact Hwf | envs_simpl; intuition auto | apply HE1; envs_simpl; intuition auto].
    + rewrite get_alloc_lt in He' by lia.
      apply (env_ok_store_alloc σ _ l'); auto; [apply Hwf | lia |].
      eapply HE2; eauto; lia.
  - (* S3 *) intros e' He'; envs_simpl; in_cases;
      first [ solve [apply (HE2 l); [apply (wf_conf_focus _ l Hwf); simpl; eapply lookup_in; eauto
                                    | rewrite H0; simpl; auto]]
            | solve [apply HE1; envs_simpl; auto] ].
  - auto.
  - (* S4a *) intros e' He'; envs_simpl; in_cases;
      first [ solve [apply (HE2 l); [apply (wf_conf_focus _ l Hwf); simpl; eapply lookup_in; eauto
                                    | rewrite H0; simpl; auto]]
            | solve [apply HE1; envs_simpl; auto] ].
  - auto.
  - (* S4b *) intros e' He'; envs_simpl; apply HE1; envs_simpl; tauto.
  - auto.
  - (* S5 *) intros e' He'; apply env_ok_set_done; apply HE1; envs_simpl; tauto.
  - intros l' Hl' e' He'. rewrite next_set in Hl'.
    destruct (Nat.eq_dec l' l) as [-> | Hne].
    + rewrite get_set_eq in He'; simpl in He'.
      apply env_ok_set_done; apply HE1; envs_simpl; auto.
    + rewrite get_set_neq in He' by auto.
      apply env_ok_set_done; eapply HE2; eauto.
  - (* S6 *) intros e' He'; envs_simpl; in_cases;
      first [ solve [intros l0 [<- | Hl0];
                     [ left; exists t2, e2; apply get_alloc_eq
                     | apply env_loc_ok_alloc; [apply (wf_conf_focus _ l0 Hwf); simpl; auto |];
                       apply (HE1 e); envs_simpl; auto ]]
            | solve [apply (env_ok_conf_alloc (CApply (VAbs l x t e) (FArg t2 e2 :: s) σ));
                     [exact Hwf | envs_simpl; intuition auto | apply HE1; envs_simpl; intuition auto]] ].
  - intros l' Hl' e' He'. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in He'; simpl in He'; destruct He' as [<- | []].
      apply (env_ok_conf_alloc (CApply (VAbs l x t e) (FArg t2 e2 :: s) σ));
        [exact Hwf | envs_simpl; intuition auto | apply HE1; envs_simpl; intuition auto].
    + rewrite get_alloc_lt in He' by lia.
      apply (env_ok_store_alloc σ _ l'); auto; [apply Hwf | lia |].
      eapply HE2; eauto; lia.
  - (* S7 *) intros e' He'; envs_simpl; in_cases;
      first [ solve [intros l0 [<- | Hl0];
                     [ right; exists (VTerm (Var x')); apply get_alloc_eq
                     | apply env_loc_ok_alloc; [apply (wf_conf_focus _ l0 Hwf); simpl; auto |];
                       apply (HE1 e); envs_simpl; auto ]]
            | solve [apply (env_ok_conf_alloc (CApply (VAbs l x t e) s σ));
                     [exact Hwf | envs_simpl; intuition auto | apply HE1; envs_simpl; intuition auto]] ].
  - intros l' Hl' e' He'. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in He'; simpl in He'; destruct He'.
    + rewrite get_alloc_lt in He' by lia.
      apply (env_ok_store_alloc σ _ l'); auto; [apply Hwf | lia |].
      eapply HE2; eauto; lia.
  - (* S8 *) intros e' He'; envs_simpl; in_cases;
      first [ solve [apply (HE2 l); [apply (wf_conf_focus _ l Hwf); simpl; auto | rewrite H; simpl; auto]]
            | solve [apply HE1; envs_simpl; auto] ].
  - auto.
  - (* S9 *) intros e' He'; apply HE1; envs_simpl; tauto.
  - auto.
  - (* S10 *) intros e' He'; apply HE1; envs_simpl; tauto.
  - auto.
  - (* S11 *) intros e' He'; apply HE1; envs_simpl; tauto.
  - auto.
Qed.

Lemma env_inv_load : forall t, env_inv (load t).
Proof.
  intros t; split; simpl.
  - intros e [<- | []] l [].
  - intros l' Hl'; lia.
Qed.

(** ** Closure terms are subterms of the initial term

    This is the property used in the proof of Lemma 5.12: "any
    applied abstraction has to be a subterm of the source term".  The
    paper argues via the ghost machine (Table 5); here it is a direct
    invariant.  Only terms _inside closures_ (and annotated
    abstractions and placeholders) are constrained; the terms built
    by (7), (10), (11) are values, never closures. *)

Definition cterms_value (v : value) : list term :=
  match v with VTerm _ => [] | VAbs _ x t _ => [Lam x t] end.

Definition cterms_storable (a : storable) : list term :=
  match a with
  | SAbs x t _ => [Lam x t]
  | SThunk t _ => [t]
  | SDone v => cterms_value v
  end.

Definition cterms_frame (f : frame) : list term :=
  match f with FArg t _ => [t] | _ => [] end.

Definition cterms_focus (k : conf) : list term :=
  match k with CEval t _ _ _ => [t] | CApply v _ _ => cterms_value v end.

Definition cterms_conf (k : conf) : list term :=
  cterms_focus k ++ flat_map cterms_frame (conf_stack k).

Definition sub_inv (t0 : term) (k : conf) : Prop :=
  (forall t, In t (cterms_conf k) -> subterm t t0) /\
  (forall l', l' < st_next (conf_store k) ->
     forall t, In t (cterms_storable (st_get (conf_store k) l')) -> subterm t t0).

Ltac cterms_simpl :=
  unfold cterms_conf, cterms_focus, conf_stack, conf_store in *;
  simpl flat_map in *; simpl cterms_frame in *; simpl cterms_value in *;
  repeat rewrite in_app_iff in *; simpl In in *.

Lemma sub_inv_step : forall t0 r k k',
  wf_conf k -> sub_inv t0 k -> step r k k' -> sub_inv t0 k'.
Proof.
  intros t0 r k k' Hwf [HS1 HS2] Hst; inversion Hst; subst; clear Hst;
    unfold sub_inv; simpl conf_store in *; split.
  - (* S1 *) intros t Ht; cterms_simpl; in_cases;
      first [ solve [apply (subterm_app_l t1 t2); apply HS1; cterms_simpl; auto]
            | solve [apply (subterm_app_r t1 t2); apply HS1; cterms_simpl; auto]
            | solve [apply HS1; cterms_simpl; auto] ].
  - auto.
  - (* S2 *) intros t' Ht'; apply HS1; cterms_simpl; tauto.
  - intros l' Hl' t' Ht'. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in Ht'; simpl in Ht'; destruct Ht' as [<- | []].
      apply HS1; cterms_simpl; auto.
    + rewrite get_alloc_lt in Ht' by lia. eapply HS2; eauto; lia.
  - (* S3 *) intros t' Ht'; cterms_simpl; in_cases;
      first [ solve [apply (HS2 l); [apply (wf_conf_focus _ l Hwf); simpl; eapply lookup_in; eauto
                                    | rewrite H0; simpl; auto]]
            | solve [apply HS1; cterms_simpl; auto] ].
  - auto.
  - (* S4a *) intros t' Ht'; cterms_simpl; in_cases;
      first [ solve [apply (HS2 l); [apply (wf_conf_focus _ l Hwf); simpl; eapply lookup_in; eauto
                                    | rewrite H0; simpl; auto]]
            | solve [apply HS1; cterms_simpl; auto] ].
  - auto.
  - (* S4b *) intros t' Ht'; cterms_simpl; in_cases; apply HS1; cterms_simpl; auto.
  - auto.
  - (* S5 *) intros t' Ht'; apply HS1; cterms_simpl; tauto.
  - intros l' Hl' t' Ht'. rewrite next_set in Hl'.
    destruct (Nat.eq_dec l' l) as [-> | Hne].
    + rewrite get_set_eq in Ht'; simpl in Ht'. apply HS1; cterms_simpl; auto.
    + rewrite get_set_neq in Ht' by auto. eapply HS2; eauto.
  - (* S6 *) intros t' Ht'; cterms_simpl; in_cases;
      first [ solve [apply (subterm_lam x); apply HS1; cterms_simpl; auto]
            | solve [apply HS1; cterms_simpl; auto] ].
  - intros l' Hl' t' Ht'. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in Ht'; simpl in Ht'; destruct Ht' as [<- | []].
      apply HS1; cterms_simpl; auto.
    + rewrite get_alloc_lt in Ht' by lia. eapply HS2; eauto; lia.
  - (* S7 *) intros t' Ht'; cterms_simpl; in_cases;
      first [ solve [apply (subterm_lam x); apply HS1; cterms_simpl; auto]
            | solve [apply HS1; cterms_simpl; auto] ].
  - intros l' Hl' t' Ht'. rewrite next_alloc in Hl'.
    destruct (Nat.eq_dec l' (st_next σ)) as [-> | Hne].
    + rewrite get_alloc_eq in Ht'; simpl in Ht'; destruct Ht'.
    + rewrite get_alloc_lt in Ht' by lia. eapply HS2; eauto; lia.
  - (* S8 *) intros t' Ht'; cterms_simpl; in_cases;
      first [ solve [apply (HS2 l); [apply (wf_conf_focus _ l Hwf); simpl; auto | rewrite H; simpl; auto]]
            | solve [apply HS1; cterms_simpl; auto] ].
  - auto.
  - (* S9 *) intros t' Ht'; apply HS1; cterms_simpl; tauto.
  - auto.
  - (* S10 *) intros t' Ht'; apply HS1; cterms_simpl; tauto.
  - auto.
  - (* S11 *) intros t' Ht'; apply HS1; cterms_simpl; tauto.
  - auto.
Qed.

Lemma sub_inv_load : forall t, sub_inv t (load t).
Proof.
  intros t; split; simpl.
  - intros t' [<- | []]; apply sub_refl.
  - intros l' Hl'; lia.
Qed.

(** ** The combined invariant of reachable configurations *)

Definition Inv (t0 : term) (k : conf) : Prop :=
  wf_conf k /\ sacyclic (conf_store k) /\ frame_inv k /\ shape_inv k /\
  annot_inv k /\ env_inv k /\ sub_inv t0 k.

Theorem Inv_step : forall t0 r k k', Inv t0 k -> step r k k' -> Inv t0 k'.
Proof.
  intros t0 r k k' [Hwf [Hac [HFI [Hsh [Hann [Henv Hsub]]]]]] Hst.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - eapply wf_conf_step; eauto.
  - eapply acyclic_step; eauto.
  - eapply frame_inv_step; eauto.
  - eapply shape_inv_step; eauto.
  - eapply annot_step; eauto.
  - eapply env_inv_step; eauto.
  - eapply sub_inv_step; eauto.
Qed.

Theorem Inv_load : forall t0, Inv t0 (load t0).
Proof.
  intros t0; refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - apply wf_conf_load.
  - apply acyclic_load.
  - apply frame_inv_load.
  - apply shape_inv_load.
  - apply annot_load.
  - apply env_inv_load.
  - apply sub_inv_load.
Qed.

(** ** The "no black hole" property, as used by Lemma 5.11

    (3): a thunk being forced is not already under evaluation;
    (7): an abstraction being normalized is not already under
         normalization. *)

Definition upd_in (l : loc) (s : stack) : bool :=
  existsb (fun f => match f with FUpd l' => Nat.eqb l l' | _ => false end) s.

Lemma upd_in_true : forall l s, upd_in l s = true <-> In (FUpd l) s.
Proof.
  intros l s; unfold upd_in; rewrite existsb_exists; split.
  - intros [f [Hf Hb]]; destruct f; try discriminate.
    apply Nat.eqb_eq in Hb; subst; auto.
  - intros H; exists (FUpd l); split; auto; simpl; apply Nat.eqb_refl.
Qed.

Lemma upd_in_false : forall l s, upd_in l s = false <-> ~ In (FUpd l) s.
Proof.
  intros l s; rewrite <- upd_in_true; destruct (upd_in l s); intuition congruence.
Qed.

Lemma frame_inv_focus_not_upd : forall k l,
  frame_inv k -> In l (locs_focus k) -> ~ In (FUpd l) (conf_stack k).
Proof.
  intros k l HFI Hl Hin.
  apply in_split in Hin; destruct Hin as [s1 [s2 Hs]].
  apply (HFI s1 l s2 Hs l); [rewrite in_app_iff; auto | apply reach_refl].
Qed.

Lemma no_black_hole_3 : forall x e s σ l,
  frame_inv (CEval (Var x) e s σ) -> lookup x e = Some l -> upd_in l s = false.
Proof.
  intros x e s σ l HFI Hlk; apply upd_in_false.
  apply (frame_inv_focus_not_upd _ l HFI); simpl; eapply lookup_in; eauto.
Qed.

Lemma no_black_hole_7 : forall l x t e s σ,
  frame_inv (CApply (VAbs l x t e) s σ) -> upd_in l s = false.
Proof.
  intros l x t e s σ HFI; apply upd_in_false.
  apply (frame_inv_focus_not_upd _ l HFI); simpl; auto.
Qed.
