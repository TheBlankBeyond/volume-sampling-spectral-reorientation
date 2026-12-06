import VolumePaper.MultiEndWishartPhysicalRidgeRate
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Finset Matrix Real Filter MeasureTheory VolumePaper.Model
open scoped BigOperators Topology ENNReal

theorem physical_row_gram_subset {N R q v : ℕ} (X : RMat N R)
    (f : Fin v ↪ Fin N) (g : Fin q ↪ Fin v) {z : ℝ} (zp : 0<z) :
    let V := X.submatrix f id
    let A := X.submatrix (g.trans f) id
    (A*Aᵀ+z • (1 : Square q))⁻¹.trace ≤ (V*Vᵀ+z • (1 : Square v))⁻¹.trace := by
  let V := X.submatrix f id
  have ps : (V*Vᵀ+z • (1 : Square v)).PosDef := by
    rw [add_comm]
    exact (Matrix.PosDef.one.smul zp).add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose V)
  have eq : (V*Vᵀ+z • (1 : Square v)).submatrix g g =
      X.submatrix (g.trans f) id*(X.submatrix (g.trans f) id)ᵀ+z • (1 : Square q) := by
    ext i j
    simp [V,Matrix.mul_apply,Matrix.one_apply,g.injective.eq_iff]
  simpa only [eq] using inverse_trace_on_subset _ ps g

/-- With a positive ridge, all selected sizes above q are protected by
the same event that protects size q. The inclusion involves actual rows
and introduces no additional subset entropy. -/
theorem physical_row_failure_monotone {N R q v : ℕ} (size : q≤v) {z H : ℝ} (zp : 0<z) :
    smallPhysicalRowMinor N R v z H ⊆ smallPhysicalRowMinor N R q z H := by
  classical
  intro X hx
  obtain ⟨J,bad⟩ := Set.mem_iUnion.mp hx
  have cj : J.val.card=v := (mem_powersetCard.mp J.property).2
  obtain ⟨D,sub,cd⟩ := exists_subset_card_eq (s:=J.val) (show q≤J.val.card by omega)
  let K : ↥(physicalRowChoices N q) := ⟨D,mem_powersetCard.mpr ⟨subset_univ _,cd⟩⟩
  let between : ↥K.val ↪ ↥J.val := ⟨fun i=>⟨i.val,sub i.property⟩,fun _ _ h=>Subtype.ext (congrArg (fun j : ↥J.val=>j.val) h)⟩
  let e := (finCongr cd.symm).trans K.val.equivFin.symm
  let p := (finCongr cj.symm).trans J.val.equivFin.symm
  let g := e.toEmbedding.trans (between.trans p.symm.toEmbedding)
  have matchLabels : g.trans (physicalRowLabels J)=physicalRowLabels K := by
    apply Function.Embedding.ext
    intro i
    change ((p (p.symm (between (e i)))).val)=_
    rw [p.apply_symm_apply]
    rfl
  have order := physical_row_gram_subset X (physicalRowLabels J) g zp
  rw [matchLabels] at order
  apply Set.mem_iUnion.mpr ⟨K,?_⟩
  change (((X.submatrix (physicalRowLabels J) id)ᵀ)ᵀ*(X.submatrix (physicalRowLabels J) id)ᵀ+z • 1)⁻¹.trace≤H at bad
  change (((X.submatrix (physicalRowLabels K) id)ᵀ)ᵀ*(X.submatrix (physicalRowLabels K) id)ᵀ+z • 1)⁻¹.trace≤H
  simp only [transpose_transpose] at bad ⊢
  exact order.trans bad

#print axioms physical_row_failure_monotone

/-- The same aspect exponent protects all larger cardinalities on the
same draw under an eventually positive vanishing ridge. -/
theorem gaussian_simultaneous_row_deficits {N q s : ℕ→ℕ} {z H : ℕ→ℝ} {g h b : ℝ}
    (grow : Tendsto q atTop atTop) (aspect : 1<g)
    (sizes : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (q n)) atTop (𝓝 0))
    (zp : ∀ᶠn in atTop,0<z n) (zero : Tendsto z atTop (𝓝 0))
    (hp : 0<h) (hl : Tendsto H atTop (𝓝 h)) (slack : aspectEntropy g-27/(64*h^2)<b) :
    ∀ᶠn in atTop, standardArray (N n) (s n+q n)
      (⋃ v : {j : ℕ // q n≤j},smallPhysicalRowMinor (N n) (s n+q n) v.val (z n) (H n*sqrt (q n))) ≤
      ENNReal.ofReal (exp ((q n:ℝ)*b)) := by
  filter_upwards [zp,gaussian_physical_minor_ridge_rate grow aspect sizes ex
    (zp.mono (fun _ ht=>ht.le)) zero hp hl slack] with n pos bound
  apply (measure_mono (Set.iUnion_subset (fun v=>physical_row_failure_monotone v.property pos))).trans bound

#print axioms gaussian_simultaneous_row_deficits
end VolumePaper.MultiEnd
