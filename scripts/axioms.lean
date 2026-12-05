-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/- The axioms of the certified checker's theorems (`just axioms`): only
Lean's standard axioms, no `sorryAx`, no `Lean.ofReduceBool`. -/
import ArenaReplay
#print axioms ArenaReplay.V.check_sound
#print axioms ArenaReplay.V.check_sound_none
#print axioms ArenaReplay.V.SmtLib.bvOp_div
#print axioms ArenaReplay.V.check_sound_checked
#print axioms ArenaReplay.V.ac_sound
#print axioms ArenaReplay.V.slice_sound
#print axioms ArenaReplay.V.lin_sound
#print axioms ArenaReplay.V.linF_sound
#print axioms ArenaReplay.V.bool_sound
#print axioms ArenaReplay.V.subst_sound
#print axioms ArenaReplay.V.cmp_sound
#print axioms ArenaReplay.V.crun_final
#print axioms ArenaReplay.V.cexplore_covers
#print axioms ArenaReplay.V.cAtom_ok
#print axioms ArenaReplay.V.eqh_ok
#print axioms ArenaReplay.V.hyp_ok
#print axioms ArenaReplay.V.pushTop_ok
#print axioms ArenaReplay.V.explore_ok
#print axioms ArenaReplay.V.Procs.vcheck_restrict_sound
#print axioms ArenaReplay.V.check_sound_vcheck
#print axioms ArenaReplay.V.Procs.vcheck_sound
#print axioms ArenaReplay.V.check_sound_vcheck_all
#print axioms ArenaReplay.V.refutes_ok
#print axioms ArenaReplay.V.fallback_sound
#print axioms ArenaReplay.V.Procs.vcheckWith_sound
#print axioms ArenaReplay.V.check_sound_vcheckWith
#print axioms ArenaReplay.V.opDef_iff
#print axioms ArenaReplay.V.formula_complete
#print axioms ArenaReplay.V.fallback_complete
#print axioms ArenaReplay.V.fallbackF_sound
#print axioms ArenaReplay.V.formula_some
#print axioms ArenaReplay.V.factFormula_complete
#print axioms ArenaReplay.V.fallbackF_complete
#print axioms ArenaReplay.V.agreeAll_exists
#print axioms ArenaReplay.V.ackC_valid
#print axioms ArenaReplay.V.vcheckWith_complete
#print axioms ArenaReplay.V.step_e_complete
#print axioms ArenaReplay.V.bvExpr_eval
#print axioms ArenaReplay.V.expand_sound
#print axioms ArenaReplay.V.keptRoots_ok
#print axioms ArenaReplay.V.solve_unsat_sound
#print axioms ArenaReplay.V.unsat_of_reduceBy
#print axioms ArenaReplay.V.unsat_of_simplify
#print axioms ArenaReplay.V.solve_unsat_sound_units
#print axioms ArenaReplay.V.solve_sat_sound
#print axioms ArenaReplay.V.unsat_of_claim
#print axioms ArenaReplay.DirectModel.run_sound
#print axioms ArenaReplay.DirectModel.curVal_eq
#print axioms ArenaReplay.DirectModel.arena_complete
#print axioms ArenaReplay.V.checkD_sound
#print axioms ArenaReplay.V.checkD_sound_vcheckWith
