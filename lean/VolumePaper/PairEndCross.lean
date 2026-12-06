import VolumePaper.PairEndPairCost
import VolumePaper.UniversalAttainment

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail

theorem orientation_shift {n : ℕ} (a : Fin n → ℝ) (u : ℝ) (Q : Square n) (hQ : Orthogonal Q) :
    orientation (fun i => a i+u) Q = u • (1 : Square n)+orientation a Q := by
  ext i j
  have H := congrArg (fun M : Square n => M i j) (show Q*Qᵀ=1 from mul_eq_one_comm.mp hQ)
  change (Q*Qᵀ) i j=(1 : Square n) i j at H
  rw [Matrix.mul_apply] at H
  simp only [transpose_apply] at H
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pairtail_orient_entry,←H,mul_sum,
    ←sum_add_distrib]
  exact sum_congr rfl (fun v _ => by ring)

theorem shifted_triple_mass (a : Fin 3 → ℝ) (u : ℝ) :
    elementary (fun i => a i+u) 2 = elementary a 2 + 2*u*(∑i,a i)+3*u^2 := by
  have h := esp_two_moment (fun i => a i+u) univ
  have h' := esp_two_moment a univ
  change 2*elementary (fun i => a i+u) 2=(_ : ℝ) at h
  change 2*elementary a 2=(_ : ℝ) at h'
  simp only [Fin.sum_univ_three] at h h' ⊢
  nlinarith only [h,h']

/-- A single physical three-dimensional orthogonal core protects every
positive-ridge cross-group pair at the explicit rational bound used in the
inverse four-parameter certificate. -/
theorem three_axis_cross_floor (a : Fin 3 → ℝ) (ha : ∀i,0≤a i) {u : ℝ} (hu : 0<u) :
    ∃ Q : Square 3,Orthogonal Q ∧ ∀i j : Fin 3,i≠j →
      2*((∑v,a v)+3*u)/(elementary a 2+2*u*(∑v,a v)+3*u^2) ≤
        (principal (u • (1 : Square 3)+orientation a Q) {i,j})⁻¹.trace := by
  let z (i : Fin 3) := a i+u
  let v (i : Fin 3) := (z i)⁻¹
  have hz (i) : 0<z i := add_pos_of_nonneg_of_pos (ha i) hu
  have hv (i) : 0<v i := inv_pos.mpr (hz i)
  have hy : 0<y v 1 := by
    unfold y
    exact div_pos (mul_pos (by norm_num) (universal_elementary_positive (by decide) v hv))
      (universal_elementary_positive (by decide) v hv)
  have eq : x v 1=y v 1 := (div_eq_one_iff_eq hy.ne').mp (universal_singleton (by decide) v hv)
  have hmean : y v 1=2*((∑v,a v)+3*u)/(elementary a 2+2*u*(∑v,a v)+3*u^2) := by
    have hp := prod_ne_zero_iff.mpr (fun i (_ : i∈(univ : Finset (Fin 3))) => (hz i).ne')
    have h₂ := universal_elementary_positive (show 2≤3 by decide) z hz
    unfold y v
    rw [elementary_reciprocal (by decide) z (fun i => (hz i).ne'),
      elementary_reciprocal (by decide) z (fun i => (hz i).ne'),
      show 3-(1+1)=1 by decide,show 3-1=2 by decide,universal_elementary_one,←shifted_triple_mass a u]
    norm_num only [Nat.cast_one]
    have hsum : ∑i,z i=(∑i,a i)+3*u := by simp [z,sum_add_distrib]
    rw [hsum]
    change (2:ℝ)*(((∑i,a i)+3*u)/(∏i,z i))/(elementary z 2/(∏i,z i))=
      2*((∑i,a i)+3*u)/elementary z 2
    field_simp [h₂.ne',hp]
  obtain ⟨Q,hQ,I,hi,hI,lower⟩ := universal_maximin_attained (show 1≤3 by decide) v hv
  have inv : (orientation v Q)⁻¹=orientation z Q := by
    rw [inverse_orientation Q hQ v (fun i => (hv i).ne')]
    simp [v]
  refine ⟨Q,hQ,?_⟩
  intro i j hij
  let J : Finset (Fin 3) := {i,j}
  have hJ : Jᶜ.card=1 := by simp [J,card_compl,hij]
  have h := lower Jᶜ hJ
  rw [←hI,eq,hmean] at h
  change _≤(principal (orientation v Q)⁻¹ Jᶜᶜ)⁻¹.trace at h
  rw [compl_compl,inv,show orientation z Q=u • (1 : Square 3)+orientation a Q from orientation_shift a u Q hQ] at h
  exact h

end VolumePaper.PairEnd

