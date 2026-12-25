import UpperBounds.Second
import UpperBounds.Search
import UpperBounds.Symmetry

/-! # The axioms behind every result

The messages of this file are the trusted base.  `propext`, `Classical.choice` and `Quot.sound` are the axioms of Lean
itself; every other name is explained in `UpperBounds/Axioms.lean`, and for the second proof in `UpperBounds/Second.lean`.
No proof uses `sorry` or `native_decide`: the commands below would show `sorryAx`, or an axiom of the compiler. -/

-- the three bounds, and the second proof of the first one
#print axioms Cube4.btm_le_49
#print axioms Cube4.obtm_le_54
#print axioms Cube4.sstm_le_51
#print axioms Cube4.btm_le_49_second
#print axioms Cube4.godsNumber_btm
#print axioms Cube4.godsNumber_obtm
#print axioms Cube4.godsNumber_sstm
-- the general steps use no axiom of this project
#print axioms Cube4.sstm_stage1_iff
#print axioms Cube4.solvable_rot
#print axioms Cube4.solvable_run
#print axioms Cube4.solvable_rename
#print axioms Cube4.reach_solves
#print axioms Cube4.good_solves
#print axioms Cube4.goal2_ready
#print axioms Cube4.paired_is_face
#print axioms Cube4.ready_solves
#print axioms Cube4.T47_btm
#print axioms Cube4.T20o_obtm
#print axioms Cube4.T28s_sstm
-- the reductions that the searches use
#print axioms Search.within_symm
#print axioms Search.not_within_axes
#print axioms Search.last_layer
#print axioms Search.within_add
#print axioms Search.within_project
#print axioms Cube4.sym_btm_stage1
#print axioms Cube4.sym_obtm_stage1
#print axioms Cube4.sym_sstm_p12
#print axioms Cube4.sym_sstm_zg
#print axioms Cube4.Good.sym
#print axioms Cube4.Good.column
#print axioms Cube4.Good.recolour
#print axioms Cube4.Near3.sym
#print axioms Cube4.Start3.sym
-- the tables of the programs
#print axioms Cube4.up4_moves
#print axioms Cube4.up4_sym
#print axioms Cube4.up4_patterns
