import VolumePaper.PairEndFiveExactAssembly

namespace VolumePaper.PairEnd

/-- Rational upper isolant from the frozen five-row spectral certificate. -/
def fiveRatioIsolant : ℚ := 7561552812809/9000000000000

theorem five_ratio_isolant_pos : (0:ℚ)<fiveRatioIsolant := by norm_num [fiveRatioIsolant]

theorem five_ratio_isolant_strict : fiveDirectConstant<(fiveRatioIsolant:ℝ) := by
  have h : Real.sqrt 17<(4123105625618:ℝ)/1000000000000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [fiveDirectConstant,fiveRatioIsolant]
  linarith only [h]

#print axioms five_ratio_isolant_strict
end VolumePaper.PairEnd
