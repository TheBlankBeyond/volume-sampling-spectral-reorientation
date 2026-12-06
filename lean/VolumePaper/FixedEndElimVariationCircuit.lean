import VolumePaper.FixedEndElimVariations

namespace VolumePaper.FixedEnd.Elimination
open Polynomial

def countSignVariations (s : List SignType) : ℕ :=
  ((s.filter (·≠0)).destutter (·≠·)).length-1

def negativeInputSigns (d : ℕ) (c : SignType) : SignType :=
  (SignType.neg)^d*c

/-- Signature readout for a real-rooted characteristic polynomial. It
uses only its finite sequence of coefficient signs. -/
def signedVariationCount (n : ℕ) (coefficientSign : ℕ→SignType) : ℤ :=
  let idx := (List.range (n+1)).reverse
  (countSignVariations (idx.map coefficientSign) : ℤ)-
    (countSignVariations (idx.map fun d => negativeInputSigns d (coefficientSign d)) : ℤ)

theorem countSignVariations_polynomial (p : ℝ[X]) (h : p≠0) :
    countSignVariations ((List.range (p.natDegree+1)).reverse.map
        (fun i => SignType.sign (p.coeff i)))=p.signVariations := by
  simp only [countSignVariations,Polynomial.signVariations,Polynomial.coeffList,
    withBotSucc_degree_eq_natDegree_add_one h,List.map_map,Function.comp_def]

theorem negativeInputSigns_coefficient (p : ℝ[X]) (d : ℕ) :
    negativeInputSigns d (SignType.sign (p.coeff d))=SignType.sign ((p.comp (-X)).coeff d) := by
  rw [coeff_comp_neg,mul_comm (p.coeff d),sign_mul]
  unfold negativeInputSigns
  rw [show SignType.sign (((-1:ℝ)^d))=(SignType.neg)^d by
    have h : (signHom : ℝ →*₀ SignType) (-1)=SignType.neg := by
      change SignType.sign (-1 : ℝ)=SignType.neg
      exact sign_neg (by norm_num)
    change (signHom : ℝ →*₀ SignType) ((-1)^d)=_
    rw [map_pow,h]]

theorem signedVariationCount_polynomial (p : ℝ[X]) (h : p≠0) :
    signedVariationCount p.natDegree (fun i => SignType.sign (p.coeff i))=
      (p.signVariations:ℤ)-((p.comp (-X)).signVariations:ℤ) := by
  have hp : p.comp (-X)≠0 := mt comp_neg_X_eq_zero_iff.mp h
  dsimp only [signedVariationCount]
  rw [countSignVariations_polynomial p h]
  simp_rw [negativeInputSigns_coefficient p]
  rw [←natDegree_comp_neg p,countSignVariations_polynomial (p.comp (-X)) hp]

#print axioms signedVariationCount_polynomial
end VolumePaper.FixedEnd.Elimination
