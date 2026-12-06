import VolumePaper.PairEndProtector

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail

def markedHead {n d : ℕ} (e : Fin d ↪ Fin n) (a : Fin d → ℝ) (i : Fin n) :=
  ∑ j, if e j=i then a j else 0

/-- Any prescribed marked Parseval core can be realized in one physical
orientation, and a uniform spectral cap on the omitted eigenvalues supplies
a Loewner envelope simultaneously for all principal inverse costs. -/
theorem marked_core_protector {n d : ℕ} (e : Fin d ↪ Fin n) (U : RMat n d) (hU : Parseval U)
    (a : Fin d → ℝ) (ha : ∀j,0≤a j) (w : Fin n → ℝ) (hw : ∀i,0<w i)
    {t : ℝ} (ht : 0<t) (hcap : ∀i,w i≤t+markedHead e a i) :
    ∃ Q : Square n, Orthogonal Q ∧ (∀ i j,Q i (e j)=U i j) ∧
      ∀ J : Finset (Fin n),
      (principal (t • (1 : Square n)+U*diagonal a*Uᵀ) J)⁻¹.trace ≤
        (principal (orientation w Q) J)⁻¹.trace := by
  classical
  obtain ⟨Q,hQ,cols⟩ := extend_parseval e U hU
  let f := markedHead e a
  let z (i : Fin n) := t+f i
  have hz (i) : 0<z i := add_pos_of_pos_of_nonneg ht (sum_nonneg (fun j _ => by
    split <;> simp [ha]))
  have eH : orientation f Q=U*diagonal a*Uᵀ := by
    ext i j
    rw [pairtail_orient_entry,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,transpose_apply,f,markedHead,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun k _ => ?_)
    simpa only [mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,cols]
  have eZ : orientation z Q=t • (1 : Square n)+U*diagonal a*Uᵀ := by
    rw [←eH]
    ext i j
    have hrows := congrArg (fun T : Square n => T i j) (show Q*Qᵀ=1 from mul_eq_one_comm.mp hQ)
    change (Q*Qᵀ) i j=(1 : Square n) i j at hrows
    rw [Matrix.mul_apply] at hrows
    simp only [transpose_apply] at hrows
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pairtail_orient_entry,z,←hrows,
      mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  refine ⟨Q,hQ,cols,?_⟩
  intro J
  have H := spectral_cap_residual w z hw hz (b:=1) (by norm_num)
    (fun i => by simpa [z,f] using hcap i) Q hQ J
  simpa only [inv_one,one_mul,eZ] using H

end VolumePaper.PairEnd

