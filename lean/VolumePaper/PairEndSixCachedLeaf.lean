import VolumePaper.PairEndSixCachedReplay
import VolumePaper.PairEndSixCover
import VolumePaper.PairEndSixIntegerMean

namespace VolumePaper.PairEnd.SixExplicitCore
open Finset Matrix VolumePaper.Model DirectCover DirectCover.FiniteCompact

def SixCacheGram (T : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  (∀j,0<columnSquareNorm T j) ∧ ∀j k : Fin 3,j≠k → ∑i,T i j*T i k=0

instance (T) : Decidable (SixCacheGram T) := by unfold SixCacheGram;infer_instance

/-- At a leaf only interval arithmetic and the two cached polynomials
per row are needed. The two matrix certificates are supplied per frame. -/
def sixCachedUse (B : FiveBox) (C : Fin 6→SixWeightRow) (K : ℤ) : Bool :=
  let X := toFive B
  decide (0≤X.h.lo ∧ 0<X.h.hi ∧ 0≤X.b.lo ∧ 0≤X.a.lo ∧ 0≤X.j.lo ∧ 0≤X.f.lo ∧ sixMeanInteger X K) &&
    sixCachedSigns X C K

theorem sixCachedUse_sound (B : FiveBox) (T : Matrix (Fin 3) (Fin 3) ℤ) (C : Fin 6→SixWeightRow)
    (K : ℤ) (gram : SixCacheGram T) (valid : SixWeightCacheValid C T) (p : sixCachedUse B C K=true) :
    useSix B T K=true := by
  obtain ⟨sc,sign⟩ := Bool.and_eq_true_iff.mp p
  let X := toFive B
  obtain ⟨h0,hp,b0,a0,j0,f0,cap⟩ := of_decide_eq_true sc
  have S0 : (0:ℚ)<FiveSpectral.S := by norm_num [FiveSpectral.S]
  have q0 (z : ℤ) (p : 0≤z) : 0≤FiveSpectral.q z := div_nonneg (by exact_mod_cast p) S0.le
  have high : 0<FiveSpectral.q X.h.hi := div_pos (by exact_mod_cast hp) S0
  have L0 (i : Fin 6) : 0≤lower X i := by
    fin_cases i
    · exact div_nonneg (q0 _ b0) high.le
    · exact q0 _ b0
    · exact q0 _ a0
    · exact q0 _ j0
    · exact q0 _ f0
    · exact le_max_left _ _
  exact decide_eq_true ⟨q0 _ h0,high,sixMeanInteger_sound X K cap,gram.1,gram.2,L0,
    sixCachedSigns_sound X T C K valid sign⟩

#print axioms sixCachedUse_sound
end VolumePaper.PairEnd.SixExplicitCore
