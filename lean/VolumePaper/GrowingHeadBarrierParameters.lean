import VolumePaper.GrowingHeadPoolLimit

namespace VolumePaper.ExpansionSpectralMean
open VolumePaper.Model

theorem joint_barrier_parameters {k N : ℕ} (hk : 0<k) (hn : k<N) {A : ℝ} (ha : 0<A) :
    let s := Real.sqrt ((k:ℝ)/(N:ℝ))
    let z := Real.sqrt ((N:ℝ)*A)
    let e := (1-s)/(1+z)
    let δ := A/(1-s-e)
    0<s ∧ s<1 ∧ 0<e ∧ 0<δ ∧
    A/δ+e=1-s ∧ -(k:ℝ)/s+N=(N:ℝ)*(1-s) ∧
    1/e+(N:ℝ)*δ=(1+z)^2/(1-s) := by
  dsimp only
  let s := Real.sqrt ((k:ℝ)/(N:ℝ))
  let z := Real.sqrt ((N:ℝ)*A)
  let e := (1-s)/(1+z)
  let δ := A/(1-s-e)
  have kn : 0<(k:ℝ) := by exact_mod_cast hk
  have Np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have sx : 0<s := Real.sqrt_pos.mpr (div_pos kn Np)
  have s1 : s<1 := by
    have h : (k:ℝ)/(N:ℝ)<1 := (div_lt_one Np).mpr (by exact_mod_cast hn)
    simpa [s] using Real.sqrt_lt_sqrt (div_nonneg kn.le Np.le) h
  have z0 : 0<z := Real.sqrt_pos.mpr (mul_pos Np ha)
  have z1 : 0<1+z := by linarith
  have ep : 0<e := div_pos (sub_pos.mpr s1) z1
  have de : 1-s-e=(1-s)*z/(1+z) := by
    change 1-s-(1-s)/(1+z)=(1-s)*z/(1+z)
    field_simp
    <;> ring
  have dp : 0<1-s-e := de.symm ▸ div_pos (mul_pos (sub_pos.mpr s1) z0) z1
  have ns : (N:ℝ)*s^2=k := by
    change (N:ℝ)*(Real.sqrt ((k:ℝ)/(N:ℝ)))^2=k
    rw [Real.sq_sqrt (div_nonneg kn.le Np.le)]
    field_simp
  have nz : z^2=(N:ℝ)*A := Real.sq_sqrt (mul_nonneg Np.le ha.le)
  change 0<s ∧ s<1 ∧ 0<e ∧ 0<δ ∧ A/δ+e=1-s ∧
    -(k:ℝ)/s+N=(N:ℝ)*(1-s) ∧ 1/e+(N:ℝ)*δ=(1+z)^2/(1-s)
  refine ⟨sx,s1,ep,div_pos ha dp,?_,?_,?_⟩
  · dsimp only [δ]
    field_simp [ha.ne',dp.ne']
    <;> ring
  · rw [←ns]
    field_simp [sx.ne']
    <;> ring
  · change 1/((1-s)/(1+z))+(N:ℝ)*(A/(1-s-e))=(1+z)^2/(1-s)
    rw [de]
    field_simp [z0.ne',z1.ne',(sub_pos.mpr s1).ne']
    nlinarith only [nz]

#print axioms joint_barrier_parameters

end VolumePaper.ExpansionSpectralMean
