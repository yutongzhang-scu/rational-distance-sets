import WithExternal
import RationalDistance.Audit

/-! Exhaustive check of the external-input allowlist, with per-result checks. -/
open RDS RDS.Literature RDS.Audit

set_option maxHeartbeats 0 in
run_cmd do
  let geom := #[``smoothParameters, ``projectiveCalculus]
  let dim := geom ++ #[``genericSmooth, ``pluricanonicalBaseChange]
  let curves := #[``genericSmooth, ``tangentDuality, ``classification, ``lineAction, ``ellipticAction]
  let power := #[``fiberedPower, ``langMap, ``pluricanonicalBaseChange]
  let original := geom ++ curves ++ power ++ #[``mazur]
  let full := original.push ``openAI
  library full
  theoremUses ``WithExternal.paper_under_BL original
  theoremUses ``WithExternal.paper full
  theoremUses ``WithExternal.theorem_1_1 full
  theoremUses ``WithExternal.theorem_1_2 full
  theoremUses ``Birational.Model.proposition_2_1 #[]
  theoremUses ``WithExternal.theorem_3_1 geom
  theoremUses ``WithExternal.corollary_3_2 dim
  theoremUses ``Squares.lemma_4_1 #[]
  theoremUses ``WithExternal.proposition_4_2 curves
  theoremUses ``WithExternal.lemma_5_1 power
  theoremUses ``WithExternal.ultrapower_BL (power.push ``openAI)

#check RDS.WithExternal.paper_under_BL
#check RDS.WithExternal.paper
#check RDS.WithExternal.theorem_1_1
#check RDS.WithExternal.theorem_1_2
#check RDS.WithExternal.total_degree
#check RDS.WithExternal.erdos_ulam
#print axioms RDS.WithExternal.paper_under_BL
#print axioms RDS.WithExternal.paper
#print axioms RDS.WithExternal.theorem_3_1
#print axioms RDS.WithExternal.lemma_5_1
