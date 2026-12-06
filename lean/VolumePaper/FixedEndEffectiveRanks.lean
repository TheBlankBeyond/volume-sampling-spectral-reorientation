import VolumePaper.FixedEndInverseParameters

namespace VolumePaper.FixedEnd
open Finset

/-- All rank and threshold parameters here use natural-number arithmetic. -/
def effectiveNoiseDen (l M : ℕ) := M^5*l^2

def effectiveDepth (l M r : ℕ) : ℕ :=
  let d := (r+1).choose 2+1
  M+d+1+d*r*M^3

def effectiveTailDen (l M r : ℕ) : ℕ :=
  let h := effectiveDepth l M r
  let e := effectiveNoiseDen l M
  max (M^2*l^2) (32*h*((240*e)^4+1)*e)

def effectiveInverseRanks (l M : ℕ) : ℕ → ℕ
  | 0 => l
  | i+1 => let r := effectiveInverseRanks l M i; r+1+effectiveTailDen l M r

def effectiveInverseCutoff (l M : ℕ) : ℕ := effectiveInverseRanks l M (4*M^3+1)

def effectiveAspectSize (l M r b : ℕ) : ℕ :=
  let H := effectiveDepth l M r
  let U := 8*H*effectiveNoiseDen l M+1
  let t := 2*b*M^2+1
  4*(U+b+H+M*(b+1)+t+1)

def effectiveInverseOnset (l M : ℕ) : ℕ :=
  let p := effectiveInverseRanks l M
  effectiveInverseCutoff l M+1+
    ∑ i : Fin (4*M^3+1),effectiveAspectSize l M (p i.val) (p (i.val+1))

theorem effective_noise_den_eq (l M : ℕ) :
    inverseNoise l M=((effectiveNoiseDen l M:ℕ):ℝ)⁻¹ := by
  simp only [inverseNoise,inverseDust,effectiveNoiseDen,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,
    mul_inv_rev,inv_pow]
  ring

theorem effective_depth_eq (l M r : ℕ) : inverseDepth l M r=effectiveDepth l M r := by
  let d := (r+1).choose 2+1
  have e : (d:ℝ)*(r:ℝ)/(inverseDust M*(M:ℝ)⁻¹)=((d*r*M^3:ℕ):ℝ) := by
    simp only [inverseDust,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  change M+d+1+⌈(d:ℝ)*(r:ℝ)/(inverseDust M*(M:ℝ)⁻¹)⌉₊=_
  rw [e,Nat.ceil_natCast]
  rfl

theorem effective_tail_den_eq {l M : ℕ} (hl : 0<l) (hm : 0<M) (r : ℕ) :
    ⌈(inverseTailCap l M r)⁻¹⌉₊=effectiveTailDen l M r := by
  let e := effectiveNoiseDen l M
  let H := effectiveDepth l M r
  let a := M^2*l^2
  let b := 32*H*((240*e)^4+1)*e
  have ep : 0<(e:ℝ) := by exact_mod_cast (show 0<e by dsimp [e,effectiveNoiseDen]; positivity)
  have hp : 0<H := by dsimp [H,effectiveDepth]; omega
  have ap : 0<(a:ℝ) := by exact_mod_cast (show 0<a by dsimp [a]; positivity)
  have en : 0<e := by exact_mod_cast ep
  have bp : 0<(b:ℝ) := by
    exact_mod_cast (show 0<b by dsimp only [b]; positivity)
  have c : (30/(inverseNoise l M/8))^4=(((240*e)^4:ℕ):ℝ) := by
    rw [effective_noise_den_eq]
    change (30/((e:ℝ)⁻¹/8))^4=_
    push_cast
    congr 1
    field_simp [ep.ne'] <;> ring
  have aeq : inverseDust M/(l:ℝ)^2=(a:ℝ)⁻¹ := by
    simp only [a,inverseDust,Nat.cast_mul,Nat.cast_pow,mul_inv_rev,div_eq_mul_inv]
    ring
  have beq : inverseNoise l M/(32*(inverseDepth l M r:ℝ)*(⌈(30/(inverseNoise l M/8))^4⌉₊+1:ℕ))=(b:ℝ)⁻¹ := by
    rw [c,Nat.ceil_natCast,effective_noise_den_eq,effective_depth_eq]
    change (e:ℝ)⁻¹/(32*(H:ℝ)*(((240*e)^4+1:ℕ):ℝ))=(b:ℝ)⁻¹
    simp only [b,Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev,div_eq_mul_inv]
  rw [inverseTailCap,aeq,beq]
  change ⌈(min (a:ℝ)⁻¹ (b:ℝ)⁻¹)⁻¹⌉₊=max a b
  rcases le_total a b with ab|ba
  · rw [max_eq_right ab,min_eq_right ((inv_anti₀ ap (by exact_mod_cast ab))),inv_inv,Nat.ceil_natCast]
  · rw [max_eq_left ba,min_eq_left ((inv_anti₀ bp (by exact_mod_cast ba))),inv_inv,Nat.ceil_natCast]

theorem effective_inverse_ranks_eq {l M : ℕ} (hl : 0<l) (hm : 0<M) (i : ℕ) :
    inverseBandRank l M i=effectiveInverseRanks l M i := by
  induction i with
  | zero => rfl
  | succ j ih => simp only [inverseBandRank,effectiveInverseRanks,ih,effective_tail_den_eq hl hm]

end VolumePaper.FixedEnd

