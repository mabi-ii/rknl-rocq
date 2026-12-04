(** Axiom audit: every headline result must be closed under the global
    context.  [make sanity] counts the queries below and fails unless
    each one reports "Closed under the global context". *)
From RKNL Require Import Framework.Potential Machine Invariants Complexity
     Progress Exec Examples.

Print Assumptions step_rule_det.
Print Assumptions Inv_step.
Print Assumptions Inv_load.
Print Assumptions no_black_hole_3.
Print Assumptions no_black_hole_7.
Print Assumptions decrease.
Print Assumptions increase.
Print Assumptions rknl_potential_bound.
Print Assumptions rknl_bilinear.
Print Assumptions rknl_bilinear_size.
Print Assumptions rknl_no_silent_loop.
Print Assumptions progress.
Print Assumptions progress_reachable.
Print Assumptions overhead_terminates.
Print Assumptions step_fn_sound.
Print Assumptions step_fn_complete.
Print Assumptions run_path.
Print Assumptions table2_steps.
Print Assumptions table2_result.
Print Assumptions table3_cn_c2_I.
Print Assumptions table3_pred_cn.
Print Assumptions table3_cn_omega.
Print Assumptions table3_cn_dub_I.
Print Assumptions table3_cn_dub_Ix.
Print Assumptions table3_final.
