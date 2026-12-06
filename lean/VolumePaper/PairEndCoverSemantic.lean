import VolumePaper.PairEndCoverSemantic0
import VolumePaper.PairEndCoverSemantic1
import VolumePaper.PairEndCoverSemantic2
import VolumePaper.PairEndCoverSemantic3

namespace VolumePaper.PairEnd.Cover.SemanticData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def semanticRootLLLRLRR : Tree := .branch .a semanticRootLLLRLRRL semanticRootLLLRLRRR
private theorem validRootLLLRLRR : checkSemantic semanticRootLLLRLRR ⟨⟨4166666666,5000000000⟩,⟨833333333,1666666666⟩,⟨0,5000000000⟩,⟨5000000000,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLLRLRRL,validRootLLLRLRRR⟩

private def semanticRootLLLRLR : Tree := .branch .t semanticRootLLLRLRL semanticRootLLLRLRR
private theorem validRootLLLRLR : checkSemantic semanticRootLLLRLR ⟨⟨4166666666,5000000000⟩,⟨0,1666666666⟩,⟨0,5000000000⟩,⟨5000000000,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLLRLRL,validRootLLLRLRR⟩

private def semanticRootLLLRL : Tree := .branch .z semanticRootLLLRLL semanticRootLLLRLR
private theorem validRootLLLRL : checkSemantic semanticRootLLLRL ⟨⟨4166666666,5000000000⟩,⟨0,1666666666⟩,⟨0,5000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLLRLL,validRootLLLRLR⟩

private def semanticRootLLLRR : Tree := .branch .z semanticRootLLLRRL semanticRootLLLRRR
private theorem validRootLLLRR : checkSemantic semanticRootLLLRR ⟨⟨4166666666,5000000000⟩,⟨0,1666666666⟩,⟨5000000000,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLLRRL,validRootLLLRRR⟩

private def semanticRootLLLR : Tree := .branch .l semanticRootLLLRL semanticRootLLLRR
private theorem validRootLLLR : checkSemantic semanticRootLLLR ⟨⟨4166666666,5000000000⟩,⟨0,1666666666⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLLRL,validRootLLLRR⟩

private def semanticRootLLL : Tree := .branch .a semanticRootLLLL semanticRootLLLR
private theorem validRootLLL : checkSemantic semanticRootLLL ⟨⟨3333333333,5000000000⟩,⟨0,1666666666⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLLL,validRootLLLR⟩

private def semanticRootLLRRL : Tree := .branch .l semanticRootLLRRLL semanticRootLLRRLR
private theorem validRootLLRRL : checkSemantic semanticRootLLRRL ⟨⟨4166666666,5000000000⟩,⟨1666666666,2499999999⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLRRLL,validRootLLRRLR⟩

private def semanticRootLLRR : Tree := .branch .t semanticRootLLRRL semanticRootLLRRR
private theorem validRootLLRR : checkSemantic semanticRootLLRR ⟨⟨4166666666,5000000000⟩,⟨1666666666,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLRRL,validRootLLRRR⟩

private def semanticRootLLR : Tree := .branch .a semanticRootLLRL semanticRootLLRR
private theorem validRootLLR : checkSemantic semanticRootLLR ⟨⟨3333333333,5000000000⟩,⟨1666666666,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLRL,validRootLLRR⟩

private def semanticRootLL : Tree := .branch .t semanticRootLLL semanticRootLLR
private theorem validRootLL : checkSemantic semanticRootLL ⟨⟨3333333333,5000000000⟩,⟨0,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLLL,validRootLLR⟩

private def semanticRootLRLLLRR : Tree := .branch .l semanticRootLRLLLRRL semanticRootLRLLLRRR
private theorem validRootLRLLLRR : checkSemantic semanticRootLRLLLRR ⟨⟨5000000000,5833333333⟩,⟨833333333,1666666666⟩,⟨0,5000000000⟩,⟨5000000000,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLLLRRL,validRootLRLLLRRR⟩

private def semanticRootLRLLLR : Tree := .branch .t semanticRootLRLLLRL semanticRootLRLLLRR
private theorem validRootLRLLLR : checkSemantic semanticRootLRLLLR ⟨⟨5000000000,5833333333⟩,⟨0,1666666666⟩,⟨0,5000000000⟩,⟨5000000000,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLLLRL,validRootLRLLLRR⟩

private def semanticRootLRLLL : Tree := .branch .z semanticRootLRLLLL semanticRootLRLLLR
private theorem validRootLRLLL : checkSemantic semanticRootLRLLL ⟨⟨5000000000,5833333333⟩,⟨0,1666666666⟩,⟨0,5000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLLLL,validRootLRLLLR⟩

private def semanticRootLRLLRR : Tree := .branch .t semanticRootLRLLRRL semanticRootLRLLRRR
private theorem validRootLRLLRR : checkSemantic semanticRootLRLLRR ⟨⟨5000000000,5833333333⟩,⟨0,1666666666⟩,⟨5000000000,10000000000⟩,⟨5000000000,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLLRRL,validRootLRLLRRR⟩

private def semanticRootLRLLR : Tree := .branch .z semanticRootLRLLRL semanticRootLRLLRR
private theorem validRootLRLLR : checkSemantic semanticRootLRLLR ⟨⟨5000000000,5833333333⟩,⟨0,1666666666⟩,⟨5000000000,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLLRL,validRootLRLLRR⟩

private def semanticRootLRLL : Tree := .branch .l semanticRootLRLLL semanticRootLRLLR
private theorem validRootLRLL : checkSemantic semanticRootLRLL ⟨⟨5000000000,5833333333⟩,⟨0,1666666666⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLLL,validRootLRLLR⟩

private def semanticRootLRLR : Tree := .branch .l semanticRootLRLRL semanticRootLRLRR
private theorem validRootLRLR : checkSemantic semanticRootLRLR ⟨⟨5833333333,6666666667⟩,⟨0,1666666666⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLRL,validRootLRLRR⟩

private def semanticRootLRL : Tree := .branch .a semanticRootLRLL semanticRootLRLR
private theorem validRootLRL : checkSemantic semanticRootLRL ⟨⟨5000000000,6666666667⟩,⟨0,1666666666⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRLL,validRootLRLR⟩

private def semanticRootLRRLLL : Tree := .branch .z semanticRootLRRLLLL semanticRootLRRLLLR
private theorem validRootLRRLLL : checkSemantic semanticRootLRRLLL ⟨⟨5000000000,5833333333⟩,⟨1666666666,2499999999⟩,⟨0,5000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRRLLLL,validRootLRRLLLR⟩

private def semanticRootLRRLL : Tree := .branch .l semanticRootLRRLLL semanticRootLRRLLR
private theorem validRootLRRLL : checkSemantic semanticRootLRRLL ⟨⟨5000000000,5833333333⟩,⟨1666666666,2499999999⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRRLLL,validRootLRRLLR⟩

private def semanticRootLRRL : Tree := .branch .t semanticRootLRRLL semanticRootLRRLR
private theorem validRootLRRL : checkSemantic semanticRootLRRL ⟨⟨5000000000,5833333333⟩,⟨1666666666,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRRLL,validRootLRRLR⟩

private def semanticRootLRR : Tree := .branch .a semanticRootLRRL semanticRootLRRR
private theorem validRootLRR : checkSemantic semanticRootLRR ⟨⟨5000000000,6666666667⟩,⟨1666666666,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRRL,validRootLRRR⟩

private def semanticRootLR : Tree := .branch .t semanticRootLRL semanticRootLRR
private theorem validRootLR : checkSemantic semanticRootLR ⟨⟨5000000000,6666666667⟩,⟨0,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLRL,validRootLRR⟩

private def semanticRootL : Tree := .branch .a semanticRootLL semanticRootLR
private theorem validRootL : checkSemantic semanticRootL ⟨⟨3333333333,6666666667⟩,⟨0,3333333333⟩,⟨0,10000000000⟩,⟨0,10000000000⟩⟩ = true := Bool.and_eq_true_iff.mpr ⟨validRootLL,validRootLR⟩

def semanticRoot : Tree := .branch .t semanticRootL semanticRootR
theorem validRoot : checkSemantic semanticRoot outer = true := Bool.and_eq_true_iff.mpr ⟨validRootL,validRootR⟩

theorem real_predicate_partition (x : Point) (ha : 1/3≤x.a ∧ x.a≤2/3)
    (ht : 0≤x.t ∧ x.t≤2/3) (hl : 0≤x.l ∧ x.l≤1) (hz : 0≤x.z ∧ x.z≤1) :
    ∃ B m, inside B x ∧ semanticPass B m=true :=
  semantic_partition semanticRoot outer x validRoot (outer_contains x ha ht hl hz)

end VolumePaper.PairEnd.Cover.SemanticData
