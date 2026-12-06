import VolumePaper.FixedEndDirectTrial
import VolumePaper.MultiEndNormalize
import VolumePaper.DiffuseAverage

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

private theorem diagonal_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ j,a j≠0) : (diagonal a)⁻¹=diagonal (fun j => (a j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal,←diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (ha i)

theorem physical_diagonal_residual {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0<a i) (I : Finset (Fin n)) :
    residual (orientation a 1) I=∑ i∈Iᶜ,a i := by
  simp only [orientation,one_mul,transpose_one,mul_one,Model.residual,diagonal_inverse _ (fun j => (ha j).ne')]
  have eq : principal (diagonal (fun i => (a i)⁻¹)) Iᶜ=diagonal (fun i : (Iᶜ : Finset (Fin n)) => (a i.val)⁻¹) := by
    ext i j; by_cases h : i=j <;> simp [principal,diagonal_apply,h,Subtype.coe_inj]
  rw [eq,diagonal_inverse (fun j : (Iᶜ : Finset (Fin n)) => (a j.val)⁻¹)
    (fun j => (inv_pos.mpr (ha j.val)).ne'),trace_diagonal]
  simp only [inv_inv]
  exact sum_coe_sort Iᶜ a

/-- The lower bound on the mean used in normalization: an arbitrary
physical k-selection leaves at least the mass following the k largest
eigenvalues in the diagonal orientation. -/
theorem sorted_tail_le_mean {n k : ℕ} (hk : k<n) (v : Fin n→ℝ) (hv : ∀ i,0<v i)
    (hs : Antitone v) :
    (∑ j∈(matchedPositions (Fin.castLEEmb hk.le))ᶜ,v j)≤y v k := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let pivot : Fin n := ⟨k,hk⟩
  apply le_trans _ (VolumePaper.Diffuse.x_le_volume_mean hk v hv)
  apply x_lower_of_orientation hk.le v hv 1 (by simp [Orthogonal,Parseval])
  intro I hI
  rw [physical_diagonal_residual v hv]
  have hcard : H.card=k := by simp [H,matchedPositions]
  have card : (I\H).card=(H\I).card := by
    have a := card_sdiff_add_card_inter I H
    have b := card_sdiff_add_card_inter H I
    rw [inter_comm] at b
    omega
  have left : (∑ j∈I\H,v j)≤(I\H).card*v pivot := by
    have h := sum_le_sum (s:=I\H) (fun j hj => hs (show pivot≤j from Nat.le_of_not_gt
      (fun lt => (mem_sdiff.mp hj).2 ((mem_initial_heads _ j).mpr lt))))
    simpa using h
  have right : (H\I).card*v pivot≤∑ j∈H\I,v j := by
    have h := sum_le_sum (s:=H\I) (fun j hj => hs (show j≤pivot from
      ((mem_initial_heads _ j).mp (mem_sdiff.mp hj).1).le))
    simpa using h
  rw [card] at left
  have cut (A B : Finset (Fin n)) :
      (∑ j∈A\B,v j)+(∑ j∈A∩B,v j)=∑ j∈A,v j := by
    have hz : A\(A∩B)=A\B := by ext; simp
    simpa only [hz] using sum_sdiff (f:=v) (inter_subset_left (s₂:=B) (s₁:=A))
  have hi := cut I H
  have hh := cut H I
  rw [inter_comm] at hh
  linarith only [left,right,hi,hh,sum_add_sum_compl I v,sum_add_sum_compl H v]

/-- An arbitrary positive spectrum can be parameterized by ordered weights
with unit mass strictly beyond the selected count and unchanged ratio. -/
theorem normalized_sorted_direct {n k : ℕ} (hk : k<n) (v : Fin n→ℝ) (hv : ∀ i,0<v i) :
    ∃ w : Fin n→ℝ, (∀ i,0<w i) ∧ Antitone w ∧
      (∑ j∈(matchedPositions (Fin.castLEEmb hk.le))ᶜ,w j)=1 ∧
      1≤y w k ∧ rho w k=rho v k := by
  obtain ⟨z,hz,ord,_,rat⟩ := MultiEnd.normalized_sorted_representative hk v hv
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let S := ∑ j∈Hᶜ,z j
  have pos : 0<S := by
    apply sum_pos (fun i _ => hz i)
    exact ⟨⟨k,hk⟩,mem_compl.mpr (fun h => (Nat.lt_irrefl k) ((mem_initial_heads _ _).mp h))⟩
  let w i := S⁻¹*z i
  have wp i : 0<w i := mul_pos (inv_pos.mpr pos) (hz i)
  have wo : Antitone w := fun _ _ h => mul_le_mul_of_nonneg_left (ord h) (inv_nonneg.mpr pos.le)
  have mass : (∑ j∈Hᶜ,w j)=1 := by
    simp only [w,←mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨w,wp,wo,mass,?_,?_⟩
  · rw [←mass]; exact sorted_tail_le_mean hk w wp wo
  · have yscale : y w k=S⁻¹*y z k := by
      simp only [y,w,universal_elementary_scale,pow_succ]
      by_cases h : elementary z k=0
      · simp [h]
      field_simp [pos.ne',h]
    rw [rho,show x w k=S⁻¹*x z k from physical_maximin_scale hk.le z hz _ (inv_pos.mpr pos),
      yscale,mul_div_mul_left _ _ (inv_ne_zero pos.ne')]
    exact rat

end
end VolumePaper.FixedEnd
