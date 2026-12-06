import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- The covariance reduction caused by selecting physical labels has a
diagonal in standardized eigen-coordinates between zero and one, of total
mass exactly the number of labels. The residual is the variance-weighted
complement of this diagonal. -/
theorem physical_explained_diagonal {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (O : Square n) (hO : Orthogonal O) (I : Finset (Fin n)) :
    let K := orientation v O
    let G := principal K I
    let Z := (Oᵀ * inclusion I)
    let H := Z * G⁻¹ * Zᵀ
    (∀ i,0≤v i*H i i ∧ v i*H i i≤1) ∧
      (∑ i,v i*H i i) = I.card ∧
      residual K I = ∑ i,v i*(1-v i*H i i) := by
  classical
  let K := orientation v O
  let S := inclusion I
  let G := principal K I
  let Z := Oᵀ*S
  let H := Z*G⁻¹*Zᵀ
  let D := diagonal (fun i => Real.sqrt (v i))
  let T := D*Z
  have hK := orientation_posDef v hv O hO
  have hG : G.PosDef := hK.submatrix Subtype.val_injective
  have hD : Dᵀ=D := by simp [D]
  have Dsq : D*D=diagonal v := by
    rw [show D=diagonal (fun i => Real.sqrt (v i)) from rfl,diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hv i).le
  have sel (A : Square n) : Sᵀ*A*S=principal A I := by
    dsimp only [S,inclusion]
    rw [transpose_submatrix,transpose_one]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * A *
      (1 : Square n).submatrix (Equiv.refl _) Subtype.val = _
    rw [one_submatrix_mul,mul_submatrix_one]
    rfl
  have g : Tᵀ*T=G := by
    calc
      Tᵀ*T = Sᵀ*O*(D*D)*Oᵀ*S := by simp only [T,Z,transpose_mul,hD,transpose_transpose,Matrix.mul_assoc]
      _ = Sᵀ*K*S := by rw [Dsq]; simp only [K,orientation,Matrix.mul_assoc]
      _ = _ := sel K
  let P := T*G⁻¹*Tᵀ
  have pt : Pᵀ=P := by simp only [P,transpose_mul,transpose_transpose,
    show G⁻¹.transpose=G⁻¹ from hG.inv.isHermitian,Matrix.mul_assoc]
  have p2 : P*P=P := by
    have inv := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
    calc
      P*P = T*(G⁻¹*(Tᵀ*T))*G⁻¹*Tᵀ := by simp only [P,Matrix.mul_assoc]
      _ = P := by rw [g,inv,Matrix.mul_one]
  have ppos : P.PosSemidef := hG.inv.posSemidef.mul_mul_conjTranspose_same T
  have cpos : (1-P).PosSemidef := by
    have c := Matrix.posSemidef_self_mul_conjTranspose (1-P)
    change ((1-P)*(1-P)ᵀ).PosSemidef at c
    simp only [transpose_sub,transpose_one,pt,Matrix.mul_sub,Matrix.sub_mul,p2,
      Matrix.mul_one,Matrix.one_mul,sub_self,sub_zero] at c
    exact c
  have tr : P.trace=(I.card:ℝ) := by
    change (T*G⁻¹*Tᵀ).trace=_
    rw [trace_mul_cycle,g,
      Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
    simp
  have pd : P=D*H*D := by simp only [P,H,T,transpose_mul,hD,Matrix.mul_assoc]
  have diag (i) : P i i=v i*H i i := by
    rw [pd,show D=diagonal (fun i => Real.sqrt (v i)) from rfl,
      Matrix.mul_diagonal,Matrix.diagonal_mul]
    nlinarith only [congrArg (fun x => x*H i i) (Real.sq_sqrt (hv i).le)]
  have bounds (i) : 0≤v i*H i i ∧ v i*H i i≤1 := by
    rw [←diag]
    exact ⟨ppos.diag_nonneg,by simpa using (sub_nonneg.mp (cpos.diag_nonneg (i:=i)))⟩
  change (∀ i,0≤v i*H i i ∧ v i*H i i≤1) ∧ _ ∧ _
  refine ⟨bounds,?_,?_⟩
  · simpa only [Matrix.trace,Matrix.diag_apply,diag] using tr
  · have extractR : K*S=K.submatrix id (Subtype.val : I→Fin n) :=
      mul_submatrix_one (Equiv.refl _) _ K
    have extractL : Sᵀ*K=K.submatrix (Subtype.val : I→Fin n) id := by
      change ((1 : Square n).submatrix id Subtype.val)ᵀ*K=_
      rw [transpose_submatrix,transpose_one]
      exact one_submatrix_mul _ (Equiv.refl _) K
    rw [←schur_trace_eq_residual K hK I,←extractR,←extractL,trace_sub,
      universal_trace_orientation v O hO]
    have rr : K*S*G⁻¹*(Sᵀ*K)=O*(diagonal v * H * diagonal v)*Oᵀ := by
      simp only [K,H,Z,orientation,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    change (∑ i,v i) - (K*S*G⁻¹*(Sᵀ*K)).trace = _
    rw [rr,trace_mul_cycle,←Matrix.mul_assoc,show Oᵀ*O=1 from hO,Matrix.one_mul]
    change (∑ i,v i)-(∑ i,(diagonal v*H*diagonal v) i i)=_
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    ring

#print axioms physical_explained_diagonal
/-- Weighted tail-budget form of the Ky Fan bound. Any revealed fraction
of each variance is at most one, and its total rank budget is at most k. -/
theorem tail_residual_floor {k t : ℕ} (v d : Fin (k+t) → ℝ) (hv : ∀ i,0≤v i)
    (hs : Antitone v) (hlo : ∀ i,0≤d i) (hhi : ∀ i,d i≤1) (hm : (∑ i,d i) ≤ k) :
    (∑ j : Fin t,v (j.natAdd k)) ≤ ∑ i,v i*(1-d i) := by
  by_cases ht : t=0
  · subst t
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using
      sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hv i) (sub_nonneg.mpr (hhi i)))
  · let z : Fin t := ⟨0,Nat.pos_of_ne_zero ht⟩
    let a := v (z.natAdd k)
    have apos : 0≤a := hv _
    have head (i : Fin k) : a ≤ v (i.castAdd t) := by
      apply hs
      change i.val ≤ k+z.val
      have := i.isLt
      omega
    have tail (j : Fin t) : v (j.natAdd k)≤a := by
      apply hs
      change k+z.val ≤ k+j.val
      simp [z]
    have low := sum_le_sum (s:=univ) (fun (i : Fin k) _ =>
      mul_le_mul_of_nonneg_right (head i) (sub_nonneg.mpr (hhi (i.castAdd t))))
    have high := sum_le_sum (s:=univ) (fun (j : Fin t) _ =>
      mul_le_mul_of_nonneg_right (tail j) (hlo (j.natAdd k)))
    rw [←mul_sum,sum_sub_distrib] at low
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at low
    rw [←mul_sum] at high
    rw [Fin.sum_univ_add] at hm ⊢
    have budget := mul_le_mul_of_nonneg_left hm apos
    have form (j : Fin t) : v (j.natAdd k)*(1-d (j.natAdd k)) =
        v (j.natAdd k)-v (j.natAdd k)*d (j.natAdd k) := by ring
    simp only [form,sum_sub_distrib]
    linarith only [low,high,budget]

/-- Tail contribution to the actual physical Schur residual. After any
k physical observations the sum beyond the first k tail eigenvalues is
available additively alongside the exact head posterior variances. -/
theorem physical_tail_plus_head {h k t : ℕ} (v : Fin (h+(k+t)) → ℝ)
    (hv : ∀ i,0<v i) (hs : Antitone v) (O : Square (h+(k+t))) (hO : Orthogonal O)
    (I : Finset (Fin (h+(k+t)))) (hI : I.card=k) :
    let K := orientation v O
    let Z := Oᵀ*inclusion I
    let H := Z*(principal K I)⁻¹*Zᵀ
    (∑ i : Fin h,v (i.castAdd (k+t))*(1-v (i.castAdd (k+t))*
      H (i.castAdd (k+t)) (i.castAdd (k+t)))) +
      (∑ j : Fin t,v ((j.natAdd k).natAdd h)) ≤ residual K I := by
  let K := orientation v O
  let Z := Oᵀ*inclusion I
  let H := Z*(principal K I)⁻¹*Zᵀ
  let d (i) := v i*H i i
  obtain ⟨bounds,trace,formula⟩ := physical_explained_diagonal v hv O hO I
  change ∀ i,0≤d i ∧ d i≤1 at bounds
  change (∑ i,d i) = (I.card:ℝ) at trace
  change residual K I = (∑ i,v i*(1-d i)) at formula
  rw [Fin.sum_univ_add,hI] at trace
  have hsum : (∑ i : Fin (k+t),d (i.natAdd h))≤k := by
    linarith only [trace,sum_nonneg (s:=univ) (fun (i : Fin h) _ =>
      (bounds (i.castAdd (k+t))).1)]
  have tail := tail_residual_floor (fun i : Fin (k+t) => v (i.natAdd h))
    (fun i => d (i.natAdd h)) (fun i => (hv _).le)
    (fun i j hij => hs (show h+i.val ≤ h+j.val from Nat.add_le_add_left hij h))
    (fun i => (bounds _).1) (fun i => (bounds _).2) hsum
  rw [Fin.sum_univ_add] at formula
  change _ ≤ residual K I
  rw [formula]
  exact add_le_add le_rfl tail

#print axioms tail_residual_floor
#print axioms physical_tail_plus_head

end VolumePaper.MultiEnd
