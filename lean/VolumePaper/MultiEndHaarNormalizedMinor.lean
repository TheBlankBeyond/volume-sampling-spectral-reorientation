import VolumePaper.MultiEndHaarMinorComparison
import VolumePaper.DesignBasis

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory Real VolumePaper.Model VolumePaper.Design
open scoped ENNReal BigOperators

theorem haar_failure_scale {N r q : ℕ} (f : Fin q ↪ Fin N) {a t z H : ℝ}
    (ap : 0<a) (tp : 0<t) (zp : 0<z) :
    haarRowFailure (r:=r) f a z H ⊆ haarRowFailure (r:=r) f (t*a) (t*z) (t⁻¹*H) := by
  intro U h
  let X := U.submatrix f id
  let B := X*Xᵀ
  let A := a • B+z • (1 : Square q)
  have ps : B.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have pd : A.PosDef := by
    dsimp only [A]; rw [add_comm]
    exact (Matrix.PosDef.one.smul zp).add_posSemidef (ps.smul ap.le)
  change ((t*a) • B+(t*z) • (1 : Square q))⁻¹.trace≤t⁻¹*H
  rw [show (t*a) • B+(t*z) • (1 : Square q)=t • A by simp [A,smul_add,smul_smul],
    inv_smul_real _ tp.ne' pd.det_pos.ne',Matrix.trace_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr tp).le

theorem haar_minor_normalized_comparison {N r q : ℕ}
    (e : Fin r ↪ Fin N) (f : Fin q ↪ Fin N) (qr : q≤r) (nr : r≤N) (qp : 0<q) (room : q+1<N)
    {u h H : ℝ} (up : 0<u) (hp : 0<H) :
    let t := ((N:ℝ)-q-1)/N
    ENNReal.ofReal (1-(t⁻¹*h)/H)*haarFrame N r e (haarRowFailure (r:=r) f N u h) ≤
      standardArray r q (smallRidgeTrace r q (t*u) H) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero qp.ne'
  obtain ⟨a,ar⟩ := Nat.exists_eq_add_of_le qr
  rw [Nat.add_comm] at ar
  subst r
  obtain ⟨s,sN⟩ := Nat.exists_eq_add_of_le nr
  rw [Nat.add_comm] at sN
  subst N
  let N := s+(a+(j+1))
  let t := ((N:ℝ)-(j+1:ℕ)-1)/N
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have cp : 0<(N:ℝ)-j-2 := by
    have h' : (j:ℝ)+2<N := by exact_mod_cast room
    linarith
  have form : (N:ℝ)-(j+1:ℕ)-1=(N:ℝ)-j-2 := by push_cast; ring
  have tp : 0<t := by dsimp [t]; rw [form]; exact div_pos cp np
  have sc : t*(N:ℝ)=(N:ℝ)-j-2 := by dsimp [t]; rw [div_mul_cancel₀ _ np.ne',form]
  have comparison := haar_physical_minor_ridge_comparison s a j e f room (mul_pos tp up) hp (h:=t⁻¹*h)
  have inc := haar_failure_scale (r:=a+(j+1)) (H:=h) f np tp up
  rw [sc] at inc
  exact (mul_le_mul_left' (measure_mono inc) _).trans comparison

#print axioms haar_minor_normalized_comparison
end VolumePaper.MultiEnd
