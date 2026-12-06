import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

/-- The interpolation matrix computed from an unnormalized real
two-row core. Positive normalizers are the squared column norms. -/
def normalizedCore (w q : Fin 2→ℝ) (W Q : ℝ) : Square 2 :=
  fun i j => ![w i/Real.sqrt W,q i/Real.sqrt Q] j

def coreCovariance (s t : Fin 2→ℝ) (S A : ℝ) : Square 2 :=
  A • vecMulVec (fun i => s i/Real.sqrt S) (fun i => s i/Real.sqrt S)+diagonal t

set_option maxHeartbeats 4000000 in
theorem fixed_core_entries (w q s t : Fin 2→ℝ) {W Q S A : ℝ}
    (wp : 0<W) (qp : 0<Q) (sp : 0<S)
    (nz : w 0*q 1-w 1*q 0≠0) :
    let X := normalizedCore w q W Q
    let G := coreCovariance s t S A
    let C := X⁻¹*G*X⁻¹ᵀ
    let d := (w 0*q 1-w 1*q 0)^2
    X.det≠0 ∧
    C 0 0 = W/(S*d)*(A*(q 1*s 0-q 0*s 1)^2+S*(q 1^2*t 0+q 0^2*t 1)) ∧
    C 1 1 = Q/(S*d)*(A*(w 0*s 1-w 1*s 0)^2+S*(w 1^2*t 0+w 0^2*t 1)) ∧
    C.det = W*Q/(S*d)*(S*t 0*t 1+A*(s 0^2*t 1+s 1^2*t 0)) := by
  let X := normalizedCore w q W Q
  let G := coreCovariance s t S A
  let C := X⁻¹*G*X⁻¹ᵀ
  let e := w 0*q 1-w 1*q 0
  let d := e^2
  let a := Real.sqrt W
  let b := Real.sqrt Q
  let c := Real.sqrt S
  have ap : 0<a := Real.sqrt_pos.2 wp
  have bp : 0<b := Real.sqrt_pos.2 qp
  have cp : 0<c := Real.sqrt_pos.2 sp
  have a2 : a^2=W := Real.sq_sqrt wp.le
  have b2 : b^2=Q := Real.sq_sqrt qp.le
  have c2 : c^2=S := Real.sq_sqrt sp.le
  have en : e≠0 := nz
  have de : X.det=e/(a*b) := by
    simp [X,det_fin_two,normalizedCore,a,b,e]
    field_simp
  have xn : X.det≠0 := by rw [de];exact div_ne_zero en (mul_ne_zero ap.ne' bp.ne')
  let J : Square 2 := !![a*q 1/e,-a*q 0/e; -b*w 1/e,b*w 0/e]
  have inv : X⁻¹=J := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X,J,normalizedCore,a,b,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
    all_goals dsimp [e] at en ⊢
    all_goals field_simp [ap.ne',bp.ne',en] <;> ring
  have g (i j : Fin 2) : G i j=A*s i*s j/c^2+if i=j then t i else 0 := by
    change _ = _
    simp [G,coreCovariance,vecMulVec_apply,Matrix.diagonal_apply,c]
    field_simp [cp.ne']
    <;> ring
  have detG : G.det=t 0*t 1+A*(s 0^2*t 1+s 1^2*t 0)/S := by
    simp only [Matrix.det_fin_two,g,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,
      if_true,if_false,add_zero,c2]
    ring
  refine ⟨xn,?_,?_,?_⟩
  · change C 0 0=W/(S*e^2)*(A*(q 1*s 0-q 0*s 1)^2+S*(q 1^2*t 0+q 0^2*t 1))
    simp only [C,inv,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,g,c2,
      show J 0 0=a*q 1/e by rfl,show J 0 1= -a*q 0/e by rfl,
      show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,if_true,if_false,add_zero]
    rw [←a2]
    field_simp [en,sp.ne'] <;> ring
  · change C 1 1=Q/(S*e^2)*(A*(w 0*s 1-w 1*s 0)^2+S*(w 1^2*t 0+w 0^2*t 1))
    simp only [C,inv,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,g,c2,
      show J 1 0= -b*w 1/e by rfl,show J 1 1=b*w 0/e by rfl,
      show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,if_true,if_false,add_zero]
    rw [←b2]
    field_simp [en,sp.ne'] <;> ring
  · change (X⁻¹*G*X⁻¹ᵀ).det=W*Q/(S*e^2)*(S*t 0*t 1+A*(s 0^2*t 1+s 1^2*t 0))
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv',de,detG,←a2,←b2]
    field_simp [en,sp.ne'] <;> ring

#print axioms fixed_core_entries

def columnSquareNorm {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) : ℤ :=
  ∑ i,T i j*T i j

def normalizedIntegralCore {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) : Square d :=
  fun i j => (T i j:ℝ)/Real.sqrt (columnSquareNorm T j:ℝ)

/-- Integer Gram data determine a genuine real orthogonal core. The
normalizations are delegated to exact square roots after the checks. -/
theorem normalized_integral_core {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (pos : ∀ j,0<columnSquareNorm T j)
    (ortho : ∀ j k,j≠k → ∑ i,T i j*T i k=0) :
    Orthogonal (normalizedIntegralCore T) := by
  let V := normalizedIntegralCore T
  let s (j : Fin d) := Real.sqrt (columnSquareNorm T j:ℝ)
  have h0 (j : Fin d) : 0<(columnSquareNorm T j:ℝ) := by exact_mod_cast pos j
  have sp (j : Fin d) : 0<s j := Real.sqrt_pos.2 (h0 j)
  have square (j : Fin d) : s j*s j=columnSquareNorm T j := Real.mul_self_sqrt (h0 j).le
  change Vᵀ*V=1
  ext j k
  have w : (Vᵀ*V) j k=(∑ i,(T i j:ℝ)*(T i k:ℝ))/(s j*s k) := by
    change (∑ i,(T i j:ℝ)/s j*((T i k:ℝ)/s k))=_
    rw [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun z _ => by rw [div_mul_div_comm,div_eq_mul_inv])
  rw [w]
  by_cases e : j=k
  · subst k
    have s' : (∑ i,(T i j:ℝ)*(T i j:ℝ))=(columnSquareNorm T j:ℝ) := by
      unfold columnSquareNorm
      push_cast
      rfl
    rw [s',square,div_self (h0 j).ne']
    simp
  · have z : (∑ i,(T i j:ℝ)*(T i k:ℝ))=0 := by exact_mod_cast (ortho j k e)
    rw [z,zero_div]
    simp [Matrix.one_apply,e]

#print axioms normalized_integral_core
end
end VolumePaper.PairEnd
