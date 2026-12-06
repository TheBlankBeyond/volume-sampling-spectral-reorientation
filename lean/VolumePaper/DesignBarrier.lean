import VolumePaper.DesignBarrierStep
import VolumePaper.DesignBasis
import Mathlib.Data.Real.Sqrt

namespace VolumePaper.Design
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

private theorem trace_inv_orthogonal {d : ℕ} (P A : Square d) (hP : Orthogonal P) :
    ((P*A*Pᵀ)⁻¹).trace = (A⁻¹).trace := by
  have hP' : P * Pᵀ = 1 := Matrix.mul_eq_one_comm.mp hP
  have hI : P⁻¹=Pᵀ := Matrix.inv_eq_right_inv hP'
  have hI' : Pᵀ⁻¹=P := Matrix.inv_eq_right_inv hP
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,hI,hI',←Matrix.mul_assoc,Matrix.trace_mul_cycle,hP,
    Matrix.one_mul]

private theorem trace_inv_posDef {d : ℕ} {A : Square d} (h : A.PosDef) :
    (A⁻¹).trace = ∑ i, (h.1.eigenvalues i)⁻¹ := by
  simpa using ProjectorLimit.trace_resolvent h.1 0
    (fun i => by simpa using (h.eigenvalues_pos i).ne')

theorem barrier_step {m d : ℕ} (hd : 0<d) {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) (A : Square d) (hA : A.PosDef)
    {ε : ℝ} (hε : 0<ε) (htr : (A⁻¹).trace ≤ ε) :
    let δ := (1+ε)⁻¹
    ∃ i, (A - δ • 1 + vecMulVec (V i) (V i)).PosDef ∧
      ((A - δ • 1 + vecMulVec (V i) (V i))⁻¹).trace ≤ (A⁻¹).trace := by
  let P : Square d := hA.1.eigenvectorUnitary
  let a := hA.1.eigenvalues
  let δ := (1+ε)⁻¹
  have hP : Orthogonal P := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hP' : P*Pᵀ=1 := Matrix.mul_eq_one_comm.mp hP
  have hD : A = P * diagonal a * Pᵀ := hA.1.spectral_theorem
  rw [trace_inv_posDef hA] at htr
  obtain ⟨i,hi,hit⟩ := diagonal_barrier_step hd (h.map_orthogonal P hP) a hA.eigenvalues_pos hε htr
  let w := (V*P) i
  have hw : P*ᵥ w = V i := by
    have hvec : w = Pᵀ *ᵥ V i := by
      funext j
      simp only [w,Matrix.mul_apply,Matrix.mulVec,Matrix.transpose_apply,dotProduct]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hvec, Matrix.mulVec_mulVec, hP', Matrix.one_mulVec]
  have hW : P * vecMulVec w w * Pᵀ = vecMulVec (V i) (V i) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hw]
  have hPunit : IsUnit P := by
    exact Matrix.isUnit_of_left_inverse hP
  have hpmap : P * diagonal (fun j => a j-δ) * Pᵀ = A - δ • 1 := by
    have H : diagonal (fun j => a j-δ) = diagonal a - δ • (1 : Square d) := by
      ext j k
      by_cases hjk : j=k <;> simp [hjk]
    rw [H,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hP',←hD]
  have hh : P*(diagonal (fun j => a j-δ)+vecMulVec w w)*Pᵀ =
      A-δ • 1+vecMulVec (V i) (V i) := by
    rw [Matrix.mul_add,Matrix.add_mul,hpmap,hW]
  refine ⟨i,?_⟩
  change (A-δ • 1+vecMulVec (V i) (V i)).PosDef ∧ _
  rw [← hh]
  refine ⟨?_, ?_⟩
  · exact hi.mul_mul_conjTranspose_same (B := P)
      (Matrix.vecMul_injective_of_isUnit hPunit)
  · rw [trace_inv_orthogonal P _ hP,trace_inv_posDef hA]
    exact hit

private def empiricalGram {m d n : ℕ} (V : RMat m d) (s : Fin n → Fin m) : Square d :=
  (V.submatrix s id)ᵀ * V.submatrix s id

private theorem empiricalGram_update {m d n : ℕ} (V : RMat m d)
    (s : Fin n → Fin m) (i : Fin m) :
    empiricalGram V (Fin.snoc s i) = empiricalGram V s + vecMulVec (V i) (V i) := by
  ext j k
  simp [empiricalGram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc,
    vecMulVec_apply]

theorem barrier_iterate {m d : ℕ} (hd : 0 < d) {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) {ε : ℝ} (hε : 0<ε) (n : ℕ) :
    let ℓ := -(d:ℝ)/ε+(n:ℝ)*(1+ε)⁻¹
    ∃ s : Fin n → Fin m,
      (empiricalGram V s - ℓ • 1).PosDef ∧
      ((empiricalGram V s - ℓ • 1)⁻¹).trace ≤ ε := by
  induction n with
  | zero =>
    let s : Fin 0 → Fin m := Fin.elim0
    have he : empiricalGram V s = 0 := by ext i j; simp [empiricalGram,Matrix.mul_apply]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    refine ⟨s, ?_⟩
    simp only [he,Nat.cast_zero,zero_mul,add_zero,neg_div,zero_sub,neg_smul,neg_neg]
    refine ⟨Matrix.PosDef.one.smul (div_pos hd' hε),?_⟩
    rw [inv_smul_real _ (div_pos hd' hε).ne' (by simp), inv_one, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    field_simp [hd'.ne',hε.ne']
    <;> linarith
  | succ n ih =>
    let δ := (1+ε)⁻¹
    let ℓ := -(d:ℝ)/ε+(n:ℝ)*δ
    obtain ⟨s,hs,htr⟩ := ih
    let A := empiricalGram V s - ℓ • 1
    obtain ⟨i,hi,hit⟩ := barrier_step hd h A hs hε htr
    refine ⟨Fin.snoc s i,?_⟩
    have he : empiricalGram V (Fin.snoc s i) -
        (-(d:ℝ)/ε+((n+1:ℕ):ℝ)*δ) • 1 = A-δ • 1+vecMulVec (V i) (V i) := by
      rw [empiricalGram_update,Nat.cast_succ,add_mul,one_mul,←add_assoc,add_smul]
      dsimp only [A,ℓ]
      abel
    change (empiricalGram V (Fin.snoc s i) -
        (-(d:ℝ)/ε+((n+1:ℕ):ℝ)*δ) • 1).PosDef ∧ _
    rw [he]
    exact ⟨hi,hit.trans htr⟩

theorem isotropic_multiset {m d n : ℕ} (hd : 0<d) (hn : d<n)
    {p : Fin m → ℝ} {V : RMat m d} (h : Isotropic p V) :
    ∃ s : Fin n → Fin m, let W := V.submatrix s id
      (Wᵀ*W - (Real.sqrt n-Real.sqrt d)^2 • (1 : Square d)).PosDef := by
  let a := Real.sqrt (n:ℝ)
  let b := Real.sqrt (d:ℝ)
  let ε := b/(a-b)
  have ha2 : a^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b^2=d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb : 0<b := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hab : b<a := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hn)
  have hε : 0<ε := div_pos hb (sub_pos.mpr hab)
  obtain ⟨s,hs,_⟩ := barrier_iterate hd h hε n
  refine ⟨s,?_⟩
  have hgap : -(d:ℝ)/ε+(n:ℝ)*(1+ε)⁻¹=(a-b)^2 := by
    rw [← ha2,← hb2]
    dsimp only [ε]
    have ha : a≠0 := (hb.trans hab).ne'
    have he : 1+b/(a-b)=a/(a-b) := by field_simp [(sub_pos.mpr hab).ne']; ring
    rw [he]
    field_simp [ha,hb.ne',(sub_pos.mpr hab).ne']
    <;> ring
  rw [hgap] at hs
  exact hs

end
end VolumePaper.Design
