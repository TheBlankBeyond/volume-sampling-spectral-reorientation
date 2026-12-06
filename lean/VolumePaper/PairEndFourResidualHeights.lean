import VolumePaper.PairEndFiniteSevenPadding

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset
noncomputable section

def prefixCount (i : Fin 5) (k : Fin 3) : ℤ :=
  ![![0,0,0],![0,0,1],![1,0,1],![1,1,1],![1,1,2]] i k

/-- Four decreasing residual eigenvalues with an upper cap yield five
nonnegative prefix-height weights. Reducing their total mass preserves
every coordinatewise lower bound obtained from these weights. -/
theorem four_residual_heights (H R z0 z1 z2 z3 : ℝ) (hp : 0<H) (rp : 0≤R)
    (h0 : z0≤H) (h1 : z1≤z0) (h2 : z2≤z1) (h3 : z3≤z2) (zp : 0≤z3)
    (bounded : R≤z0+z1+z2+z3) :
    ∃p : Fin 5→ℝ,(∀i,0≤p i) ∧ (∑i,p i)=1 ∧
      (∑i,p i*((i.val:ℝ)*H-R))=0 ∧
      ∀k : Fin 3,(∑i,p i*(H*(prefixCount i k:ℝ)))≤![z1,z2,z0+z3] k := by
  let Z := z0+z1+z2+z3
  let t := R/Z
  have z0p : 0≤z0 := by linarith
  have z1p : 0≤z1 := by linarith
  have z2p : 0≤z2 := by linarith
  have Zp : 0≤Z := by dsimp [Z];linarith
  have tp : 0≤t := div_nonneg rp Zp
  have t1 : t≤1 := by
    rcases eq_or_lt_of_le Zp with e|e
    · simp [t,←e]
    · exact (div_le_one e).mpr bounded
  have tZ : t*Z=R := by
    by_cases e : Z=0
    · have b : R≤0 := bounded.trans_eq e
      simp [t,e,le_antisymm b rp]
    · exact div_mul_cancel₀ R e
  let p : Fin 5→ℝ := ![(H-t*z0)/H,t*(z0-z1)/H,t*(z1-z2)/H,t*(z2-z3)/H,t*z3/H]
  have cap : t*z0≤H := (mul_le_of_le_one_left z0p t1).trans h0
  refine ⟨p,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [p] <;> apply div_nonneg _ hp.le
    · exact sub_nonneg.mpr cap
    · exact mul_nonneg tp (sub_nonneg.mpr h1)
    · exact mul_nonneg tp (sub_nonneg.mpr h2)
    · exact mul_nonneg tp (sub_nonneg.mpr h3)
    · exact mul_nonneg tp zp
  · simp [p,Fin.sum_univ_succ]
    field_simp
    ring
  · simp [p,Fin.sum_univ_succ]
    dsimp [Z] at tZ
    field_simp
    linear_combination H*tZ
  · intro k
    have e0 := mul_le_of_le_one_left z0p t1
    have e1 := mul_le_of_le_one_left z1p t1
    have e2 := mul_le_of_le_one_left z2p t1
    have e3 := mul_le_of_le_one_left zp t1
    fin_cases k <;> norm_num [p,prefixCount,Fin.sum_univ_succ] <;> field_simp <;> nlinarith

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
