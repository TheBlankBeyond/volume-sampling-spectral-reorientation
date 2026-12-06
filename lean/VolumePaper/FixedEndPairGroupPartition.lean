import VolumePaper.FixedEndPairFrameClusters

namespace VolumePaper.FixedEnd.PairLocal
open Finset Real
open scoped Real BigOperators
noncomputable section

/-- Label and unwrap the three original arcs. Removing a full turn
preserves both coordinates and all pair cosine slacks. The original
three anchors have their specified labels. -/
theorem lifted_cluster_partition {ι : Type*} (φ : ι→ℝ) (a b c : ι) (e : ℝ)
    (ep : 0≤e) (small : 8*e<2*π/3) (zero : φ a=0) (range : ∀i,0≤φ i ∧ φ i≤2*π)
    (ab : 2*π/3-2*e≤φ b ∧ φ b≤2*π/3+e)
    (bc : 2*π/3-2*e≤φ c-φ b ∧ φ c-φ b≤2*π/3+e)
    (ca : 2*π/3-2*e≤2*π-φ c ∧ 2*π-φ c≤2*π/3+e)
    (cover : ∀i,φ i≤3*e ∨ 2*π-φ i≤3*e ∨ |φ i-φ b|≤3*e ∨ |φ i-φ c|≤3*e) :
    ∃ (g : ι→Fin 3) (θ : ι→ℝ),
      g a=0 ∧ g b=1 ∧ g c=2 ∧ θ a=0 ∧ θ b=φ b ∧ θ c=φ c ∧
      (∀i,cos (θ i)=cos (φ i) ∧ sin (θ i)=sin (φ i)) ∧
      (∀i j,cos (θ i-θ j)=cos (φ i-φ j)) ∧
      (∀i,|θ i-(![0,φ b,φ c] : Fin 3→ℝ) (g i)|≤3*e) ∧
      (∀i,|θ i-(![0,2*π/3,4*π/3] : Fin 3→ℝ) (g i)|≤5*e) := by
  classical
  let g (i : ι) : Fin 3 := if φ i≤3*e ∨ 2*π-φ i≤3*e then 0 else if |φ i-φ b|≤3*e then 1 else 2
  let θ (i : ι) := if 2*π-φ i≤3*e then φ i-2*π else φ i
  have seedB : ¬(φ b≤3*e ∨ 2*π-φ b≤3*e) := by push_neg; constructor <;> linarith only [ep,small,ab.1,ab.2,Real.pi_pos]
  have seedC : ¬(φ c≤3*e ∨ 2*π-φ c≤3*e) := by push_neg; constructor <;> linarith only [ep,small,ca.1,ca.2,Real.pi_pos]
  have diff : ¬|φ c-φ b|≤3*e := by intro h; linarith only [le_of_abs_le h,bc.1,small,ep]
  have close (i : ι) : |θ i-(![0,φ b,φ c] : Fin 3→ℝ) (g i)|≤3*e := by
    by_cases high : 2*π-φ i≤3*e
    · rw [show g i=0 by dsimp [g]; rw [if_pos (Or.inr high)],show θ i=φ i-2*π by dsimp [θ]; rw [if_pos high]]
      change |φ i-2*π-0|≤3*e
      rw [sub_zero]
      rw [abs_of_nonpos (by linarith only [(range i).2])]
      linarith only [high]
    rw [show θ i=φ i by dsimp [θ]; rw [if_neg high]]
    by_cases low : φ i≤3*e
    · rw [show g i=0 by dsimp [g]; rw [if_pos (Or.inl low)]]
      simpa only [Matrix.cons_val_zero,sub_zero,abs_of_nonneg (range i).1] using low
    have outside : ¬(φ i≤3*e ∨ 2*π-φ i≤3*e) := not_or.mpr ⟨low,high⟩
    by_cases mid : |φ i-φ b|≤3*e
    · rw [show g i=1 by dsimp [g]; rw [if_neg outside,if_pos mid]]
      exact mid
    · rw [show g i=2 by dsimp [g]; rw [if_neg outside,if_neg mid]]
      exact (((cover i).resolve_left low).resolve_left high).resolve_left mid
  have trigo i : cos (θ i)=cos (φ i) ∧ sin (θ i)=sin (φ i) := by
    dsimp [θ]; split_ifs <;> simp
  have ideals (i : Fin 3) :
      |(![0,φ b,φ c] : Fin 3→ℝ) i-(![0,2*π/3,4*π/3] : Fin 3→ℝ) i|≤2*e := by
    fin_cases i <;> simp <;> try positivity
    · exact abs_le.mpr ⟨by linarith only [ab.1],by linarith only [ab.2,ep]⟩
    · exact abs_le.mpr ⟨by linarith only [ca.2,ep],by linarith only [ca.1]⟩
  refine ⟨g,θ,by simp [g,zero,show 0≤3*e by positivity],by dsimp [g]; rw [if_neg seedB,if_pos (by simp; positivity)],
    by dsimp [g]; rw [if_neg seedC,if_neg diff],by simp [θ,zero,show ¬2*π≤3*e by linarith only [small,ep,Real.pi_pos]],
    by dsimp [θ]; rw [if_neg (fun h => seedB (Or.inr h))],by dsimp [θ]; rw [if_neg (fun h => seedC (Or.inr h))],trigo,?_,close,?_⟩
  · intro i j
    simp only [Real.cos_sub,(trigo i).1,(trigo i).2,(trigo j).1,(trigo j).2]
  · intro i
    have add := abs_sub_le (θ i) ((![0,φ b,φ c] : Fin 3→ℝ) (g i)) ((![0,2*π/3,4*π/3] : Fin 3→ℝ) (g i))
    linarith only [add,close i,ideals (g i)]

end
end VolumePaper.FixedEnd.PairLocal

