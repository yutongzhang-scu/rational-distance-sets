import RationalDistance
import RationalDistance.Audit

/-! Run with lake env lean Audit.lean. This file imports no literature inputs. -/
set_option maxHeartbeats 0 in
run_cmd do
  RDS.Audit.library #[]
  RDS.Audit.theoremUses ``RDS.paper #[]

#check RDS.References.theorem_1_1
#check RDS.References.theorem_1_2
#check RDS.Birational.Model.proposition_2_1
#check RDS.References.theorem_3_1
#check RDS.References.corollary_3_2
#check RDS.Squares.lemma_4_1
#check RDS.References.proposition_4_2
#check RDS.Ultra.lang_lemma_5_1
#check RDS.paper

#print axioms RDS.main_one
#print axioms RDS.Birational.Model.proposition_2_1
#print axioms RDS.References.theorem_3_1
#print axioms RDS.References.corollary_3_2
#print axioms RDS.Squares.lemma_4_1
#print axioms RDS.References.proposition_4_2
#print axioms RDS.Ultra.lang_lemma_5_1
#print axioms RDS.References.theorem_1_1
#print axioms RDS.References.theorem_1_2
#print axioms RDS.paper
