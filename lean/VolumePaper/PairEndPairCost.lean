import VolumePaper.PairEndReplicate
import VolumePaper.PairEndGenericCore

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model

theorem inverse_trace_pair {n : ℕ} (A : Square n) {i j : Fin n} (hij : i≠j) :
    (principal A {i,j})⁻¹.trace=(A i i+A j j)/(A i i*A j j-A i j*A j i) := by
  classical
  let J : Finset (Fin n) := {i,j}
  let e := PairSharp.pairEquiv i j hij
  let T := principal A J
  let M := T.submatrix e e
  have htr : T⁻¹.trace=M⁻¹.trace := by
    rw [show M=T.submatrix e e by rfl,inv_submatrix_equiv]
    exact (e.sum_comp (fun a : J => T⁻¹ a a)).symm
  change T⁻¹.trace=_
  rw [htr,Matrix.inv_def,trace_smul,Matrix.adjugate_fin_two,trace_fin_two_of,Matrix.det_fin_two]
  simp [M,T,principal,e,PairSharp.pairEquiv,Matrix.submatrix_apply,Ring.inverse_eq_inv',div_eq_mul_inv]
  ring

private theorem rational_pair {t p q d f u v : ℝ} (hp : 0<p) (hq : 0<q) :
    ((t+d/p)+(t+f/q))/((t+d/p)*(t+f/q)-(u/(Real.sqrt p*Real.sqrt q))*(v/(Real.sqrt q*Real.sqrt p))) =
      (2*t*p*q+d*q+f*p)/(t^2*p*q+t*d*q+t*f*p+d*f-u*v) := by
  have hn : (t+d/p)+(t+f/q)=(2*t*p*q+d*q+f*p)/(p*q) := by field_simp; ring
  have hd : (t+d/p)*(t+f/q)-(u/(Real.sqrt p*Real.sqrt q))*(v/(Real.sqrt q*Real.sqrt p)) =
      (t^2*p*q+t*d*q+t*f*p+d*f-u*v)/(p*q) := by
    rw [div_mul_div_comm,show (Real.sqrt p*Real.sqrt q)*(Real.sqrt q*Real.sqrt p)=p*q by
      rw [show Real.sqrt p*Real.sqrt q*(Real.sqrt q*Real.sqrt p)=
        (Real.sqrt p)^2*(Real.sqrt q)^2 by ring,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]]
    field_simp; ring
  rw [hn,hd,div_div_div_cancel_right₀ (mul_ne_zero hp.ne' hq.ne')]

/-- The exact physical regularized pair trace for an arbitrary replicated
core. Different row labels and distinct copies of the same row are included. -/
theorem replicated_pair_trace {r d n : ℕ} (U : RMat r d) (b : Fin r → ℕ) (hb : ∀i,0<b i)
    (E : (Σ i : Fin r, Fin (b i)) ≃ Fin n) (a : Fin d → ℝ) (t : ℝ)
    (i j : Fin r) (u : Fin (b i)) (v : Fin (b j)) (hne : E ⟨i,u⟩≠E ⟨j,v⟩) :
    let W := repeatedRows U b E
    let C := U*diagonal a*Uᵀ
    let p : ℝ := b i
    let q : ℝ := b j
    (principal (t • (1 : Square n)+W*diagonal a*Wᵀ) {E ⟨i,u⟩,E ⟨j,v⟩})⁻¹.trace =
      (2*t*p*q+C i i*q+C j j*p)/
      (t^2*p*q+t*C i i*q+t*C j j*p+C i i*C j j-C i j*C j i) := by
  dsimp only
  rw [inverse_trace_pair _ hne]
  have hp : 0<(b i:ℝ) := by exact_mod_cast hb i
  have hq : 0<(b j:ℝ) := by exact_mod_cast hb j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,if_true,
    if_neg hne,if_neg hne.symm,mul_one,mul_zero,zero_add,repeated_covariance_entry,
    Real.mul_self_sqrt hp.le,Real.mul_self_sqrt hq.le]
  exact rational_pair hp hq

end VolumePaper.PairEnd

