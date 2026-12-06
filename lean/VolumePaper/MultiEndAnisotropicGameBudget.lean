import VolumePaper.MultiEndCompressed
import VolumePaper.MultiEndReserveDebit

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Complete any prescribed strong frame while retaining each capped eigenweight. -/
theorem orient_inverse_with_weights {s k : ℕ} (v : Fin (s+k) → ℝ) (hv : ∀ i,0<v i)
    (U : RMat (s+k) s) (hU : Parseval U) (b : Fin s→ℝ) {c : ℝ} (hc : 0≤c)
    (hstrong : ∀ j : Fin s, (v (j.castAdd k))⁻¹ ≤ (b j)^2)
    (hweak : ∀ j : Fin k, (v (j.natAdd s))⁻¹ ≤ c) :
    ∃ O : Square (s+k), Orthogonal O ∧ (∀ i j, O i (j.castAdd k) = U i j) ∧
      (c • (1 : Square (s+k)) + (U*diagonal b)*(U*diagonal b)ᵀ - (orientation v O)⁻¹).PosSemidef := by
  classical
  let incl : Fin s ↪ Fin (s+k) :=
    ⟨fun j => j.castAdd k, fun i j h => Fin.ext (congrArg (fun z : Fin (s+k) => z.val) h)⟩
  obtain ⟨O,hO,hcols⟩ := extend_parseval incl U hU
  have col (i : Fin (s+k)) (j : Fin s) : O i (j.castAdd k) = U i j := hcols i j
  let strong : Fin (s+k) → ℝ := Fin.addCases (fun i => (b i)^2) (fun _ => 0)
  have he : ∀ j, 0 ≤ c+strong j-(v j)⁻¹ := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [strong] using (show 0 ≤ c+(b i)^2-(v (i.castAdd k))⁻¹ by linarith [hstrong i])
    · simpa [strong] using sub_nonneg.mpr (hweak i)
  have hpos : (orientation (fun j => c+strong j-(v j)⁻¹) O).PosSemidef :=
    (posSemidef_diagonal_iff.mpr he).mul_mul_conjTranspose_same O
  have hs : orientation strong O = (U*diagonal b)*(U*diagonal b)ᵀ := by
    ext i j
    rw [pairtail_orient_entry, Fin.sum_univ_add]
    rw [Matrix.mul_apply]
    simp only [strong,Fin.addCases_left,Fin.addCases_right,col,mul_zero,zero_mul,
      Finset.sum_const_zero,add_zero,Matrix.transpose_apply,Matrix.mul_diagonal]
    apply sum_congr rfl; intro a _; ring
  have dd : diagonal (fun j => c+strong j-(v j)⁻¹) =
      c • (1 : Square (s+k)) + diagonal strong - diagonal (fun j => (v j)⁻¹) := by
    ext i j
    by_cases h : i=j <;> simp [diagonal_apply,one_apply,h]
  refine ⟨O,hO,col,?_⟩
  rw [inverse_orientation _ hO _ (fun i => (hv i).ne'), ←hs]
  simpa only [orientation,dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,show O*Oᵀ=1 from mul_eq_one_comm.mp hO] using hpos

/-- Lower bounds in the cost units of the original positive spectrum for all
physical sets and diagonal row scales of the chosen orientation. -/
theorem anisotropic_inverse_scaled_selection {s k : ℕ} (v : Fin (s+k) → ℝ) (hv : ∀ i,0<v i)
    (U : RMat (s+k) s) (hU : Parseval U) (b : Fin s→ℝ) {c : ℝ} (hc : 0≤c)
    (hstrong : ∀ j : Fin s, (v (j.castAdd k))⁻¹ ≤ (b j)^2)
    (hweak : ∀ j : Fin k, (v (j.natAdd s))⁻¹ ≤ c) :
    ∃ O : Square (s+k), Orthogonal O ∧ (∀ i j, O i (j.castAdd k) = U i j) ∧
    ∀ (J : Finset (Fin (s+k))) (q : J → ℝ) (a D : ℝ), 0≤a → 0<D →
      (∀ i, 0<q i) → (∀ i, a ≤ (q i)^2) → (∀ i,c*(q i)^2 ≤ D) →
      let V := diagonal q * rows (U*diagonal b) J
      a * (D • (1 : Matrix J J ℝ) + (V*Vᵀ))⁻¹.trace ≤
        (principal (orientation v O)⁻¹ J)⁻¹.trace := by
  classical
  obtain ⟨O,hO,hcol,cap⟩ := orient_inverse_with_weights v hv U hU b hc hstrong hweak
  refine ⟨O,hO,hcol,?_⟩
  intro J q a D ha hD hq hlo hhi
  let A := principal (orientation v O)⁻¹ J
  let R := rows (U*diagonal b) J
  let S := diagonal q
  let V := S*R
  let F := D • (1 : Matrix J J ℝ) + (V*Vᵀ)
  have hA : A.PosDef := (orientation_posDef v hv O hO).inv.submatrix Subtype.val_injective
  have hS : S.conjTranspose=S := by simp [S]
  have hSt : Sᵀ=S := by simp [S]
  have hSA : (S*A*S).PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B:=S) (by
      intro x y h
      funext j
      have hj := congrFun h j
      simpa [S,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul,(hq j).ne'] using hj)
    rwa [hS] at h
  have hG : (V*Vᵀ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  have hF : F.PosDef := (Matrix.PosDef.one.smul hD).add_posSemidef hG
  have pr : (c • (1 : Matrix J J ℝ) + (R*Rᵀ) - A).PosSemidef := by
    convert cap.submatrix (Subtype.val : J → Fin (s+k)) using 1
    ext i j
    simp [A,principal,R,rows,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.one_apply,
      Subtype.coe_inj,Matrix.transpose_apply]
  have localCap := pr.mul_mul_conjTranspose_same S
  rw [hS] at localCap
  have diagGap : (D • (1 : Matrix J J ℝ)-c • (S*S)).PosSemidef := by
    have h := posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (hhi j))
    convert h using 1
    rw [show S=diagonal q from rfl,diagonal_mul_diagonal]
    ext i j
    by_cases eq : i=j <;> simp [eq,diagonal_apply,Matrix.one_apply,pow_two]
  have gramEq : S*(R*Rᵀ)*S = V*Vᵀ := by simp only [V,transpose_mul,hSt,Matrix.mul_assoc]
  have H := diagGap.add localCap
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,gramEq] at H
  have gap : (F-S*A*S).PosSemidef := by
    convert H using 1
    dsimp only [F]
    abel
  have traceBound := (inverse_difference_psd hSA hF gap).trace_nonneg
  rw [trace_sub] at traceBound
  exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp traceBound) ha).trans
    (scaled_inverse_trace A hA q (fun i => (hq i).ne') a hlo)

/-- The true prescribed-spectrum game admits a minimizing omitted set obeying
the anisotropically weighted inverse bound, for any chosen Parseval frame. -/
theorem anisotropic_omission_game_budget {r t k : ℕ} (fit : k≤r+t) (v : Fin (r+t)→ℝ)
    (vp : ∀j,0<v j) (U : RMat (r+t) r) (pu : Parseval U) (b : Fin r→ℝ) {c : ℝ}
    (cn : 0≤c) (strong : ∀j : Fin r,(v (j.castAdd t))⁻¹≤(b j)^2)
    (weak : ∀j : Fin t,(v (j.natAdd r))⁻¹≤c) :
    ∃J : Finset (Fin (r+t)),J.card=r+t-k ∧ ∀(z : J→ℝ) (a D : ℝ),0≤a → 0<D →
      (∀i,0<z i) → (∀i,a≤(z i)^2) → (∀i,c*(z i)^2≤D) →
      let V := diagonal z*rows (U*diagonal b) J
      a*(D • (1 : Matrix J J ℝ)+V*Vᵀ)⁻¹.trace≤x v k := by
  obtain ⟨O,ort,_,budget⟩ := anisotropic_inverse_scaled_selection v vp U pu b cn strong weak
  obtain ⟨I,card,cost⟩ := physical_selection_at_budget fit v vp O ort
  refine ⟨Iᶜ,by rw [card_compl,Fintype.card_fin,card],?_⟩
  intro z a D an dp zp lo hi
  exact (budget Iᶜ z a D an dp zp lo hi).trans cost

#print axioms anisotropic_omission_game_budget
end VolumePaper.MultiEnd
