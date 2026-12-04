(** * Reproducing the examples of the paper on the formal machine

    - Section 4.1 / Table 2: the elaborate example execution takes
      exactly 27 transitions and yields [c (λz0.z0) (λz0.z0)];
    - Section 4.2 / Table 3: the empirical execution lengths of the
      five term families, for [1 <= n <= 9], coincide with the closed
      forms printed in the paper.

    Every count below is the length of a [path] of the relation
    [step] (by [run_path] and [step_fn_sound]), hence an instance of
    Theorem 5.13.  These checks are the main evidence that the
    formal machine is the machine of the paper. *)

Require Import List Arith Lia.
Import ListNotations.
From RKNL Require Import Framework.Potential Lambda.Terms RKNL.Machine
     RKNL.Exec RKNL.Complexity.

(** ** Terms *)

Definition vx : var := 0.  Definition vy : var := 1.  Definition vz : var := 2.
Definition vf : var := 3.  Definition vn : var := 4.  Definition ve : var := 5.
Definition vc : var := 6.  (* a free variable *)

Definition I : term := Lam vx (Var vx).
Definition K : term := Lam vx (Lam vy (Var vx)).
(** [K̲], the normal form of [K I] *)
Definition Ku : term := Lam vx (Lam vy (Var vy)).
Definition pair : term := Lam vx (Lam vy (Lam vf (App (App (Var vf) (Var vx)) (Var vy)))).
Definition dub : term := Lam vx (Lam vf (App (App (Var vf) (Var vx)) (Var vx))).
Definition omega : term := Lam vx (App (Var vx) (Var vx)).
Definition Omega : term := App omega omega.

Fixpoint iter (n : nat) (f t : term) : term :=
  match n with 0 => t | S n => App f (iter n f t) end.

(** Church numerals [c_n = λf.λx. f^n x] *)
Definition church (n : nat) : term := Lam vf (Lam vx (iter n (Var vf) (Var vx))).

(** [pred := λn.λf.λx. (n (λe. pair (e K̲) (f (e K̲))) (pair x x)) K].
    (The underlines are lost in a text extraction of the paper; this
    is the reading that reproduces Table 3.) *)
Definition pred : term :=
  Lam vn (Lam vf (Lam vx
    (App (App (App (Var vn)
                   (Lam ve (App (App pair (App (Var ve) Ku))
                                (App (Var vf) (App (Var ve) Ku)))))
              (App (App pair (Var vx)) (Var vx)))
         K))).

(** Fresh variables are [base + ℓ]; [base] exceeds every source variable. *)
Definition base : var := 100.
Definition fuel : nat := 200000.

(** ** Table 2 *)

Definition A : term := Lam vy (Lam vz (App I (Var vz))).
Definition table2_term : term :=
  App (Lam vx (App (App (Var vc) (Var vx)) (Var vx))) (App A Omega).

Example table2_steps : steps base fuel table2_term = 27.
Proof. vm_compute; reflexivity. Qed.

(** The result is [c (λz0.z0) (λz0.z0)]; the fresh variable [z0] is
    [base + 5] here, and it is shared between the two copies because
    the normal form of [A Ω] is memoized (cf. step 26 of Table 2). *)
Example table2_result :
  exists σ, result base fuel table2_term =
    CApply (VTerm (App (App (Var vc) (Lam 105 (Var 105))) (Lam 105 (Var 105)))) [] σ.
Proof. eexists; vm_compute; reflexivity. Qed.

(** The potential along the run (Figure 1): it starts at [Φt(t0) = 66]
    and strictly decreases on every non-beta transition (Lemma 5.11).
    Unlike the plot of the paper, which garbage-collects unreachable
    locations, the potential here keeps the placeholders of applied
    abstractions, so it increases at the beta steps. *)
Fixpoint potential_trace (n : nat) (k : conf) : list (nat * option rule) :=
  match n with
  | 0 => []
  | S n =>
      match step_fn base k with
      | None => [(Φk k, None)]
      | Some (r, k') => (Φk k, Some r) :: potential_trace n k'
      end
  end.

Example table2_potential_start : Φk (load table2_term) = 66.
Proof. vm_compute; reflexivity. Qed.

Fixpoint decreasing_off_beta (l : list (nat * option rule)) : bool :=
  match l with
  | (p, Some r) :: ((p', _) :: _) as l' =>
      (if is_beta r then true else Nat.ltb p' p) && decreasing_off_beta l'
  | _ => true
  end.

Example table2_potential_decreases :
  decreasing_off_beta (potential_trace 100 (load table2_term)) = true.
Proof. vm_compute; reflexivity. Qed.

(** ** Table 3 *)

Definition ns : list nat := [1; 2; 3; 4; 5; 6; 7; 8; 9].

Definition fam_cn_c2_I (n : nat) : term := App (App (church n) (church 2)) I.
Definition fam_pred_cn (n : nat) : term := App pred (church n).
Definition fam_cn_omega (n : nat) : term := Lam vx (App (App (church n) omega) (Var vx)).
Definition fam_cn_dub_I (n : nat) : term := App (App (church n) dub) I.
Definition fam_cn_dub_Ix (n : nat) : term :=
  App (App (church n) dub) (Lam vx (App I (Var vx))).

Example table3_cn_c2_I :
  map (fun n => steps base fuel (fam_cn_c2_I n)) ns =
  map (fun n => 10 * 2 ^ n + 5 * n + 5) ns.
Proof. vm_compute; reflexivity. Qed.

Example table3_pred_cn :
  map (fun n => steps base fuel (fam_pred_cn n)) ns =
  map (fun n => 30 * n + 41) ns.
Proof. vm_compute; reflexivity. Qed.

Example table3_cn_omega :
  map (fun n => steps base fuel (fam_cn_omega n)) ns =
  map (fun n => 9 * n + 15) ns.
Proof. vm_compute; reflexivity. Qed.

Example table3_cn_dub_I :
  map (fun n => steps base fuel (fam_cn_dub_I n)) ns =
  map (fun n => 18 * n + 15) ns.
Proof. vm_compute; reflexivity. Qed.

Example table3_cn_dub_Ix :
  map (fun n => steps base fuel (fam_cn_dub_Ix n)) ns =
  map (fun n => 18 * n + 20) ns.
Proof. vm_compute; reflexivity. Qed.

(** All runs above reach a final configuration (the fuel is enough). *)
Example table3_final :
  forallb (fun n =>
    is_final (result base fuel (fam_cn_c2_I n)) &&
    is_final (result base fuel (fam_pred_cn n)) &&
    is_final (result base fuel (fam_cn_omega n)) &&
    is_final (result base fuel (fam_cn_dub_I n)) &&
    is_final (result base fuel (fam_cn_dub_Ix n)))%bool ns = true.
Proof. vm_compute; reflexivity. Qed.

(** Theorem 5.13 checked numerically on one run: [|ρ| <= (|ρ|β + 1)·Φt(t0)]. *)
Fixpoint count_beta (n : nat) (k : conf) : nat :=
  match n with
  | 0 => 0
  | S n => match step_fn base k with
           | None => 0
           | Some (r, k') => (if is_beta r then 1 else 0) + count_beta n k'
           end
  end.

Example table2_bound :
  Nat.leb (steps base fuel table2_term)
          ((count_beta fuel (load table2_term) + 1) * Φt table2_term) = true.
Proof. vm_compute; reflexivity. Qed.
