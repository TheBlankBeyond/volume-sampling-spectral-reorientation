import VolumePaper.PairEndCrossClosed
import VolumePaper.PairEndPhysicalBlocks

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Every proposed physical orientation admits distinguished labels whose
two-label inverse trace is at most the value of the maximized game. The
witness applies to every positive normalization of the same entries. -/
theorem physical_worst_pair {k : ℕ} (w : Fin (k+2) → ℝ) (hw : ∀i,0<w i)
    (O : Square (k+2)) (hO : Orthogonal O) :
    ∃ i j : Fin (k+2),i≠j ∧ ∀ B : ℝ,0<B →
      let C := B • orientation w O
      let T := x (fun i => (w i)⁻¹) k / B
      0<T ∧ 1≤T*C i i ∧ 1≤T*C j j ∧ C i i+C j j≤T*(C i i*C j j-(C i j)^2) := by
  classical
  let v i := (w i)⁻¹
  let Z := orientation v O
  let A := orientation w O
  have hv i : 0<v i := inv_pos.mpr (hw i)
  have hA : A.PosDef := orientation_posDef _ hw O hO
  let F := {z : ℝ | ∃ I : Finset (Fin (k+2)), I.card=k ∧ z=residual Z I}
  have hf : F.Finite := (Set.finite_range (residual Z)).subset (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
  obtain ⟨I,hi⟩ := (powersetCard_nonempty.mpr (by simp) : ((univ : Finset (Fin (k+2))).powersetCard k).Nonempty)
  have he : F.Nonempty := ⟨_,I,(mem_powersetCard.mp hi).2,rfl⟩
  obtain ⟨J,hJ,eq⟩ := he.csInf_mem hf
  have lower : sInf F≤x v k := by
    apply x_lower_of_orientation (by omega) v hv O hO
    intro I hi
    exact csInf_le hf.bddBelow ⟨I,hi,rfl⟩
  have hJ' : Jᶜ.card=2 := by simp [card_compl,hJ]
  obtain ⟨i,j,hij,hij'⟩ := card_eq_two.mp hJ'
  have hZ : Z⁻¹=A := by
    rw [show Z=orientation v O from rfl,inverse_orientation O hO v (fun i => (hv i).ne')]
    simp [v,A]
  rw [eq] at lower
  change (principal Z⁻¹ Jᶜ)⁻¹.trace≤_ at lower
  rw [hZ,hij',inverse_trace_pair _ hij] at lower
  have sym : A j i=A i j := by simpa using hA.isHermitian.apply i j
  rw [sym,←sq] at lower
  let f : Fin 2 → Fin (k+2) := ![i,j]
  have inj : Function.Injective f := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [f,hij,hij.symm]
  have hd := (hA.submatrix inj).det_pos
  rw [Matrix.det_fin_two] at hd
  change 0<A i i*A j j-A i j*A j i at hd
  rw [sym,←sq] at hd
  have htrace := (div_le_iff₀ hd).mp lower
  have h₁ : 0<A i i := hA.diag_pos
  have h₂ : 0<A j j := hA.diag_pos
  have hx : 0<x v k := (div_pos (add_pos h₁ h₂) hd).trans_le lower
  have HH : A i i+A j j≤x v k*(A i i*A j j) := htrace.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hx.le)
  have hdi : 1≤x v k*A i i := by apply (le_of_mul_le_mul_right _ h₂); nlinarith only [HH,h₁]
  have hdj : 1≤x v k*A j j := by apply (le_of_mul_le_mul_right _ h₁); nlinarith only [HH,h₂]
  refine ⟨i,j,hij,?_⟩
  intro B hB
  change 0<x v k/B ∧ 1≤x v k/B*(B*A i i) ∧ 1≤x v k/B*(B*A j j) ∧
    B*A i i+B*A j j≤x v k/B*((B*A i i)*(B*A j j)-(B*A i j)^2)
  have scale (d : ℝ) : x v k/B*(B*d)=x v k*d := by field_simp
  refine ⟨div_pos hx hB,by simpa only [scale] using hdi,by simpa only [scale] using hdj,?_⟩
  field_simp
  exact htrace

end VolumePaper.PairEnd
