import VolumePaper.MultiEndHaarAspectUnion
import VolumePaper.MultiEndHaarFullFrame
import VolumePaper.MultiEndWishartRowDeficits

namespace VolumePaper.MultiEnd
open Matrix Finset Filter Real MeasureTheory VolumePaper.Model
open scoped Topology BigOperators ENNReal

theorem haar_minor_raw_scaling {N r q : ℕ} (U : RMat N r) (z H : ℝ) :
    U∈someHaarMinor (q:=q) z H ↔
      (sqrt (N:ℝ)) • U ∈ smallPhysicalRowMinor N r q z H := by
  classical
  simp only [someHaarMinor,smallPhysicalRowMinor,Set.mem_iUnion,Set.mem_preimage]
  apply exists_congr
  intro J
  let f := physicalRowLabels J
  let X := U.submatrix f id
  change ((N:ℝ) • (X*Xᵀ)+z • (1 : Square q))⁻¹.trace≤H ↔
    (((((sqrt (N:ℝ)) • U).submatrix f id)ᵀ)ᵀ*(((sqrt (N:ℝ)) • U).submatrix f id)ᵀ+z • (1 : Square q))⁻¹.trace≤H
  rw [transpose_transpose]
  change _ ↔ ((sqrt (N:ℝ) • X)*(sqrt (N:ℝ) • X)ᵀ+z • (1 : Square q))⁻¹.trace≤H
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (Nat.cast_nonneg N)]

theorem haar_row_deficit_monotone {N r q v : ℕ} (size : q≤v) {z H : ℝ} (zp : 0<z) :
    someHaarMinor (N:=N) (r:=r) (q:=v) z H ⊆ someHaarMinor (q:=q) z H := by
  intro U h
  exact (haar_minor_raw_scaling U z H).mpr (physical_row_failure_monotone size zp ((haar_minor_raw_scaling U z H).mp h))

theorem haar_minor_full_rank_of_le {N r q : ℕ} (e : Fin r ↪ Fin N) (f : Fin q ↪ Fin N)
    (qr : q≤r) (rn : r≤N) : ∀ᵐ U ∂haarFrame N r e,((U.submatrix f id)*(U.submatrix f id)ᵀ).PosDef := by
  obtain ⟨a,ar⟩ := Nat.exists_eq_add_of_le qr
  rw [Nat.add_comm] at ar; subst r
  obtain ⟨s,sN⟩ := Nat.exists_eq_add_of_le rn
  rw [Nat.add_comm] at sN; subst N
  exact haar_minor_full_rank s a q e f

/-- One Haar sample protects the entire row-deficit window and every
larger observed set, including a vanishing ridge that may equal zero. -/
theorem haar_robust_all_row_deficits {N q s : ℕ→ℕ} (e : ∀n,Fin (s n+q n) ↪ Fin (N n))
    (fit : ∀n,s n+q n≤N n) {g h : ℝ} (grow : Tendsto q atTop atTop) (aspect : 1<g)
    (sizes : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (q n)) atTop (𝓝 0))
    {u : ℕ→ℝ} (nonneg : ∀ᶠn in atTop,0≤u n) (zero : Tendsto u atTop (𝓝 0))
    (hp : 0<h) (below : h<aspectCoefficient g) {ε : ℝ} (tolerance : 0<ε) :
    ∀ᶠ n in atTop, haarFrame (N n) (s n+q n) (e n)
      (⋃ v : {j : ℕ // q n≤j ∧ j≤s n+q n},
        someHaarMinor (q:=v.val) (u n) (h*sqrt (q n))) < ENNReal.ofReal ε := by
  let z := fun n=>u n+1/(q n:ℝ)
  have qr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have inv : Tendsto (fun n=>(1:ℝ)/q n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop qr
  have zl : Tendsto z atTop (𝓝 0) := by simpa [z] using zero.add inv
  have zp : ∀ᶠn in atTop,0<z n := by
    filter_upwards [nonneg,grow.eventually_gt_atTop 0] with n nn pos
    exact add_pos_of_nonneg_of_pos nn (one_div_pos.mpr (by exact_mod_cast pos))
  filter_upwards [haar_all_minor_aspect e fit grow aspect sizes ex zp zl hp below tolerance,
    zp,nonneg,grow.eventually_gt_atTop 0] with n bound posit nn pq
  let r := s n+q n
  let μ := haarFrame (N n) r (e n)
  let H := h*sqrt (q n)
  have Np : 0<(N n:ℝ) := by exact_mod_cast (show 0<N n by have := fit n; omega)
  let I := {j : ℕ // q n≤j ∧ j≤r}
  have rank (v : I) (J : ↥(physicalRowChoices (N n) v.val)) :
      ∀ᵐ U ∂μ, ((U.submatrix (physicalRowLabels J) id)*(U.submatrix (physicalRowLabels J) id)ᵀ).PosDef := by
    exact haar_minor_full_rank_of_le (e n) (physicalRowLabels J) v.property.2 (fit n)
  have all := ae_all_iff.mpr (fun v : I=>ae_all_iff.mpr (rank v))
  apply (measure_mono_ae ?_).trans_lt bound
  filter_upwards [all] with U ok
  intro bad
  obtain ⟨v,sel⟩ := Set.mem_iUnion.mp bad
  obtain ⟨J,low⟩ := Set.mem_iUnion.mp sel
  have lifted := (haar_zero_ridge_monotone (physicalRowLabels J) U Np nn
    (show u n≤z n from le_add_of_nonneg_right (by positivity)) (ok v J)).trans low
  exact haar_row_deficit_monotone v.property.1 posit (Set.mem_iUnion.mpr ⟨J,lifted⟩)

#print axioms haar_robust_all_row_deficits
end VolumePaper.MultiEnd
