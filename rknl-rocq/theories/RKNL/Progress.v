(** * Progress and termination of overhead transitions

    Lemma 5.14 of the paper starts with "the pattern matching of the
    machine is exhaustive ... thus the machine never gets stuck".  For
    the machine of Table 1 this is only true on reachable
    configurations (e.g. a variable bound to an abstraction
    placeholder, or an annotated abstraction whose location holds a
    thunk, would be stuck); the paper appeals to the ghost machine
    RKNLi.  Here it is a consequence of the invariants [env_inv] and
    [annot_inv]. *)

Require Import List Arith Lia.
Import ListNotations.
From RKNL Require Import Framework.Potential Framework.Store Lambda.Terms
     RKNL.Machine RKNL.Invariants RKNL.Complexity.

Theorem progress : forall t0 k,
  Inv t0 k -> final k \/ exists r k', step r k k'.
Proof.
  intros t0 k [Hwf [Hac [HFI [Hsh [[HA1 HA2] [[HE1 HE2] Hsub]]]]]].
  destruct k as [t e s σ | v s σ].
  - (* ▽-configurations *)
    destruct t as [x | t1 t2 | x t]; right.
    + destruct (lookup x e) as [l |] eqn:Hlk.
      * assert (Hok : env_loc_ok σ l).
        { apply (HE1 e); [unfold envs_conf; simpl; auto |]. eapply lookup_in; eauto. }
        destruct Hok as [[t2 [e2 Hget]] | [v Hget]].
        -- exists R3, (CEval t2 e2 (FUpd l :: s) σ); econstructor; eauto.
        -- exists R4, (CApply v s σ); econstructor; eauto.
      * exists R4, (CApply (VTerm (Var x)) s σ); constructor; auto.
    + exists R1, (CEval t1 e (FArg t2 e :: s) σ); constructor.
    + exists R2, (CApply (VAbs (st_next σ) x t e) s (alloc σ (SAbs x t e))); constructor.
  - (* △-configurations *)
    assert (Habs : forall l x t e, v = VAbs l x t e -> reify_pos s ->
              exists r k', step r (CApply v s σ) k').
    { intros l x t e -> Hr.
      destruct (HA1 l x t e eq_refl) as [Hget | [n Hget]]; simpl in Hget.
      - eexists R7, _; eapply (S7 l x t e s σ 0); eauto.
      - exists R8, (CApply (VTerm n) s σ); constructor; auto. }
    destruct s as [| f s'].
    + destruct v as [t | l x t e].
      * left; exists t, σ; auto.
      * right; eapply Habs; eauto; simpl; auto.
    + right; destruct f as [t2 e2 | t1 | x' | l'].
      * destruct v as [t | l x t e].
        -- exists R9, (CEval t2 e2 (FApp t :: s') σ); constructor.
        -- eexists R6, _; constructor.
      * destruct v as [t | l x t e].
        -- exists R10, (CApply (VTerm (App t1 t)) s' σ); constructor.
        -- eapply Habs; eauto; simpl; auto.
      * destruct v as [t | l x t e].
        -- exists R11, (CApply (VTerm (Lam x' t)) s' σ); constructor.
        -- eapply Habs; eauto; simpl; auto.
      * eexists R5, _; constructor.
Qed.

(** From the initial configuration of any term, every reachable
    configuration is final or can step. *)
Corollary progress_reachable : forall t0 k,
  reachable step (load t0) k -> final k \/ exists r k', step r k k'.
Proof.
  intros t0 k Hr; eapply progress.
  eapply Inv_reachable; eauto; [apply Inv_step | apply Inv_load].
Qed.

(** Termination of overhead: from any reachable configuration, a run
    without beta-transitions has at most [Φk k] steps (this is the
    "finite number of steps" argument in the proof of Lemma 5.14). *)
Corollary overhead_terminates : forall t0 k ls k',
  reachable step (load t0) k -> path step k ls k' -> nbeta ls = 0 ->
  length ls <= Φk k.
Proof.
  intros t0 k ls k' Hr HP Hn.
  eapply rknl_no_silent_loop; eauto.
  eapply Inv_reachable; eauto; [apply Inv_step | apply Inv_load].
Qed.
