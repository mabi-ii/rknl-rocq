(** * The RKNL abstract machine (Table 1 of the paper)

    Syntactic categories (Table 1):

    - identifiers [x], terms [t];
    - locations [ℓ] (natural numbers, allocated in increasing order);
    - environments [e : Identifiers -> Locations], represented as
      association lists (later bindings shadow earlier ones);
    - closures [(t, e)];
    - values [v ::= t | ℓ := (λx.t, e)];
    - storable values [⊥% | c% | v!];
    - stores [σ], frames [f ::= □c | t□ | λx.□ | ℓ:=□], stacks;
    - configurations [⟨c, s, σ⟩▽] and [⟨v, s, σ⟩△].

    Two deliberate refinements with respect to the printed Table 1,
    both documented in the accompanying log:

    1. The placeholder [⊥%] created by transition (2) is annotated with
       the closure [(λx.t, e)] whose normal form will eventually be
       memoized there ([SAbs x t e]).  The machine never reads this
       annotation (transition (7) only tests that the location holds a
       placeholder), so this is a ghost field.  It is needed to make
       the store potential of Table 6 a function of the configuration
       (the paper recovers the closure from an occurrence of
       [ℓ := (λx.t, e)] "in [k]").

    2. Transitions (7) and (8) fire only when the top of the stack is
       neither an argument frame [□c] (otherwise (6) applies) nor an
       update frame [ℓ := □] (otherwise (5) applies); i.e. only at
       "reification points": empty stack, [λx.□] or [t□].  This is
       what the prose of Section 4 and the ghost machine RKNLi (Table
       5, frame [⌈□⌉]) prescribe; the printed Table 1 omits the side
       condition.  With it the choice of rule is deterministic
       ([step_rule_det]).  None of the complexity proofs uses the side
       condition, so the bounds hold for the unrestricted machine too.

    The fresh variable [x̌] of transition (7) is chosen
    nondeterministically (any [x']); every property proved here is
    universally quantified over transition sequences and therefore
    holds for any deterministic name supply. *)

Require Import List Arith Lia.
Import ListNotations.
From RKNL Require Import Lambda.Terms Framework.Store.

(** ** Environments *)

Definition env := list (var * loc).

Fixpoint lookup (x : var) (e : env) : option loc :=
  match e with
  | [] => None
  | (y, l) :: e' => if Nat.eqb x y then Some l else lookup x e'
  end.

Definition locs_env (e : env) : list loc := map snd e.

Lemma lookup_in : forall x e l, lookup x e = Some l -> In l (locs_env e).
Proof.
  induction e as [| [y l'] e IH]; simpl; intros l H; [discriminate |].
  destruct (Nat.eqb x y); [inversion H; auto | right; auto].
Qed.

(** ** Values, storable values, frames, configurations *)

Inductive value : Type :=
| VTerm : term -> value                        (* a term (in normal form) *)
| VAbs  : loc -> var -> term -> env -> value.  (* ℓ := (λx.t, e) *)

Inductive storable : Type :=
| SAbs   : var -> term -> env -> storable   (* ⊥%, annotated with (λx.t, e) *)
| SThunk : term -> env -> storable          (* (t, e)% *)
| SDone  : value -> storable.               (* v! *)

Definition locs_value (v : value) : list loc :=
  match v with
  | VTerm _ => []
  | VAbs l _ _ e => l :: locs_env e
  end.

Definition locs_storable (a : storable) : list loc :=
  match a with
  | SAbs _ _ e => locs_env e
  | SThunk _ e => locs_env e
  | SDone v => locs_value v
  end.

(** Contents of unallocated locations. *)
Definition sdefault : storable := SDone (VTerm (Var 0)).

Lemma locs_sdefault : locs_storable sdefault = [].
Proof. reflexivity. Qed.

Definition sstore := store storable.

Inductive frame : Type :=
| FArg : term -> env -> frame   (* □ (t, e) *)
| FApp : term -> frame          (* t □ *)
| FLam : var -> frame           (* λx.□ *)
| FUpd : loc -> frame.          (* ℓ := □ *)

Definition stack := list frame.

Inductive conf : Type :=
| CEval  : term -> env -> stack -> sstore -> conf   (* ⟨(t, e), s, σ⟩▽ *)
| CApply : value -> stack -> sstore -> conf.        (* ⟨v, s, σ⟩△ *)

Definition conf_stack (k : conf) : stack :=
  match k with CEval _ _ s _ => s | CApply _ s _ => s end.

Definition conf_store (k : conf) : sstore :=
  match k with CEval _ _ _ σ => σ | CApply _ _ σ => σ end.

(** Reification points: the stack does not start with an argument
    frame (rule (6) would apply) nor with an update frame (rule (5)
    would apply). *)
Definition reify_pos (s : stack) : Prop :=
  match s with
  | [] => True
  | FLam _ :: _ => True
  | FApp _ :: _ => True
  | _ => False
  end.

(** ** Transitions

    Labels name the transitions of Table 1; the two cases of (4) share
    the label [R4]. *)

Inductive rule : Type :=
| R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10 | R11.

Inductive step : rule -> conf -> conf -> Prop :=
| S1 : forall t1 t2 e s σ,
    step R1 (CEval (App t1 t2) e s σ)
            (CEval t1 e (FArg t2 e :: s) σ)
| S2 : forall x t e s σ,
    step R2 (CEval (Lam x t) e s σ)
            (CApply (VAbs (st_next σ) x t e) s (alloc σ (SAbs x t e)))
| S3 : forall x e s σ l t2 e2,
    lookup x e = Some l ->
    st_get σ l = SThunk t2 e2 ->
    step R3 (CEval (Var x) e s σ)
            (CEval t2 e2 (FUpd l :: s) σ)
| S4a : forall x e s σ l v,
    lookup x e = Some l ->
    st_get σ l = SDone v ->
    step R4 (CEval (Var x) e s σ)
            (CApply v s σ)
| S4b : forall x e s σ,
    lookup x e = None ->
    step R4 (CEval (Var x) e s σ)
            (CApply (VTerm (Var x)) s σ)
| S5 : forall v l s σ,
    step R5 (CApply v (FUpd l :: s) σ)
            (CApply v s (set σ l (SDone v)))
| S6 : forall l x t e t2 e2 s σ,
    step R6 (CApply (VAbs l x t e) (FArg t2 e2 :: s) σ)
            (CEval t ((x, st_next σ) :: e) s (alloc σ (SThunk t2 e2)))
| S7 : forall l x t e s σ x' xa ta ea,
    st_get σ l = SAbs xa ta ea ->
    reify_pos s ->
    step R7 (CApply (VAbs l x t e) s σ)
            (CEval t ((x, st_next σ) :: e)
                   (FLam x' :: FUpd l :: s)
                   (alloc σ (SDone (VTerm (Var x')))))
| S8 : forall l x t e s σ v,
    st_get σ l = SDone v ->
    reify_pos s ->
    step R8 (CApply (VAbs l x t e) s σ)
            (CApply v s σ)
| S9 : forall t t2 e2 s σ,
    step R9 (CApply (VTerm t) (FArg t2 e2 :: s) σ)
            (CEval t2 e2 (FApp t :: s) σ)
| S10 : forall t1 t2 s σ,
    step R10 (CApply (VTerm t2) (FApp t1 :: s) σ)
             (CApply (VTerm (App t1 t2)) s σ)
| S11 : forall t x s σ,
    step R11 (CApply (VTerm t) (FLam x :: s) σ)
             (CApply (VTerm (Lam x t)) s σ).

(** Loading and unloading. *)
Definition load (t : term) : conf :=
  CEval t [] [] (empty sdefault).

Definition final (k : conf) : Prop :=
  exists t σ, k = CApply (VTerm t) [] σ.

(** Beta-transitions are the (6)-transitions. *)
Definition is_beta (r : rule) : bool :=
  match r with R6 => true | _ => false end.

(** ** Sanity check: the rule applicable to a configuration is unique.

    This is the content of "both machines are deterministic" in
    Section 5.6, once the side condition of (7)/(8) is made explicit.
    (The target configuration is unique too, up to the choice of the
    fresh variable in (7).) *)
Lemma step_rule_det : forall r1 r2 k k1 k2,
  step r1 k k1 -> step r2 k k2 -> r1 = r2.
Proof.
  intros r1 r2 k k1 k2 H1 H2.
  inversion H1; subst; inversion H2; subst; auto;
    try congruence; try (simpl in *; contradiction).
Qed.

Lemma final_no_step : forall k r k', final k -> ~ step r k k'.
Proof.
  intros k r k' [t [σ ->]] H; inversion H.
Qed.
