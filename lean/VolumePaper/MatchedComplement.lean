import VolumePaper.PhysicalRidgeTheorem
import VolumePaper.MatchedOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace VolumePaper.Model
open Matrix Finset

/-- The greater complementary block has the smaller Gram resolvent trace
and the explicit dimensional surplus. No lower-eigenvalue restriction. -/
theorem rectangular_complement_trace {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (a : ℝ) (ha : a ≠ 0)
    (hB : IsUnit (a • (1 : Matrix κ κ ℝ) - X.transpose * X).det) :
    ((a • (1 : Matrix ι ι ℝ) - X * X.transpose)⁻¹).trace =
      ((Fintype.card ι : ℝ)-Fintype.card κ)/a +
        ((a • (1 : Matrix κ κ ℝ) - X.transpose * X)⁻¹).trace := by
  let A := a • (1 : Matrix ι ι ℝ)-X*X.transpose
  let B := a • (1 : Matrix κ κ ℝ)-X.transpose*X
  have hXB : A*X = X*B := by
    simp [A,B,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have hinv : A⁻¹ = a⁻¹ • ((1 : Matrix ι ι ℝ)+X*B⁻¹*X.transpose) := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one, ← Matrix.mul_assoc, hXB]
    rw [Matrix.mul_assoc X B B⁻¹, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
    change a⁻¹ • (A+X*X.transpose)=1
    dsimp [A]
    rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ ha, one_smul]
  change A⁻¹.trace = _ + B⁻¹.trace
  rw [hinv, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_mul_comm (X*B⁻¹)]
  have hprod : X.transpose*(X*B⁻¹) = a • B⁻¹ - 1 := by
    have h := Matrix.mul_nonsing_inv B hB
    change (a • (1 : Matrix κ κ ℝ) - X.transpose*X)*B⁻¹ = 1 at h
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc] at h
    rw [← h]
    abel
  rw [hprod, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul]
  field_simp
  ring

noncomputable def complementSpectrum {n d : ℕ} (e : Fin d ↪ Fin n) (t : ℝ) (i : Fin n) : ℝ :=
  (t + if i ∈ matchedPositions e then 0 else 1)⁻¹

theorem exists_complement_embedding {n d : ℕ} (e : Fin d ↪ Fin n) :
    ∃ f : Fin (n-d) ↪ Fin n, ∀ t, complementSpectrum e t = matchedSpectrum f t := by
  classical
  let S := (matchedPositions e)ᶜ
  have hs : Fintype.card S = n-d := by rw [Fintype.card_coe, show S = (matchedPositions e)ᶜ from rfl, card_compl]; simp [matchedPositions]
  let a := (Fintype.equivFinOfCardEq hs).symm
  let f : Fin (n-d) ↪ Fin n := a.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have hr : matchedPositions f = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact (a j).property
    · intro hi
      exact mem_map.mpr ⟨a.symm ⟨i,hi⟩,mem_univ _, by simp [f]⟩
  refine ⟨f, fun t => funext (fun i => ?_)⟩
  by_cases h : i ∈ matchedPositions e <;> simp [complementSpectrum, matchedSpectrum, hr, S, h]

theorem complement_inverse {n d : ℕ} (e : Fin d ↪ Fin n) (O : Square n)
    (hO : Orthogonal O) {t : ℝ} (ht : 0 < t) :
    (orientation (complementSpectrum e t) O)⁻¹ =
    (1+t) • (1 : Square n) - (O.submatrix id e) * (O.submatrix id e).transpose := by
  classical
  have hne i : complementSpectrum e t i ≠ 0 := by
    unfold complementSpectrum
    apply inv_ne_zero
    split <;> linarith
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.mp hO
  rw [inverse_orientation O hO _ hne]
  have hdiag : diagonal (fun i => (complementSpectrum e t i)⁻¹) =
      (1+t) • (1 : Square n) - diagonal (fun i => if i ∈ matchedPositions e then 1 else 0) := by
    ext i j
    by_cases he : i = j
    · subst j
      by_cases h : i ∈ matchedPositions e <;> simp [complementSpectrum, h]
      ring
    · simp [he]
  rw [orientation, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hO']
  congr 1
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.submatrix_apply, id_eq,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ← Finset.sum_filter]
  have hr : univ.filter (fun i => i ∈ matchedPositions e) = matchedPositions e := by ext; simp
  rw [hr, matchedPositions, Finset.sum_map]

theorem rows_compl_sum {n d : ℕ} (U : RMat n d) (hU : Parseval U) (I : Finset (Fin n)) :
    (rows U I).transpose * rows U I + (rows U Iᶜ).transpose * rows U Iᶜ = 1 := by
  ext i j
  have h := congrArg (fun A : Square d => A i j) hU
  change (∑ k, U k i * U k j) = _ at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, rows, Matrix.submatrix_apply, id_eq]
  rw [sum_coe_sort I (fun k => U k i * U k j), sum_coe_sort Iᶜ (fun k => U k i * U k j),
    sum_add_sum_compl, h]

theorem complement_residual {n : ℕ} (e : Fin 2 ↪ Fin n) (O : Square n)
    (hO : Orthogonal O) {t : ℝ} (ht : 0 < t) (I : Finset (Fin n)) (hI : I.card = 2) :
    residual (orientation (complementSpectrum e t) O) I =
    ((n:ℝ)-4)/(1+t) + ridgeCost (O.submatrix id e) I t := by
  classical
  let U := O.submatrix id e
  let X := rows U Iᶜ
  let Y := rows U I
  have hsplit : Y.transpose * Y + X.transpose * X = 1 :=
    rows_compl_sum U (compressed_orthogonal_parseval e O hO) I
  have hshift : (1+t) • (1 : Square 2) - X.transpose * X = t • 1 + Y.transpose * Y := by
    rw [add_smul, one_smul]
    conv_lhs => lhs; lhs; rw [← hsplit]
    abel
  have hps : (Y.transpose * Y).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Y
  have hp : (t • (1 : Square 2) + Y.transpose * Y).PosDef := (Matrix.PosDef.one.smul ht).add_posSemidef hps
  have hp' : principal ((1+t) • (1 : Square n) - U * U.transpose) Iᶜ =
      (1+t) • (1 : Matrix ↥(Iᶜ : Finset (Fin n)) ↥(Iᶜ : Finset (Fin n)) ℝ) - X * X.transpose := by
    ext i j
    change (1+t) * (1 : Square n) i.val j.val - _ = (1+t) * (1 : Matrix ↥(Iᶜ : Finset (Fin n)) ↥(Iᶜ : Finset (Fin n)) ℝ) i j - _
    congr 2
    simp only [Matrix.one_apply, Subtype.coe_inj]
  rw [residual, complement_inverse e O hO ht, hp',
    rectangular_complement_trace X (1+t) (by linarith) (by rw [hshift]; exact isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    hshift]
  have hsmall : (t • (1 : Square 2) + Y.transpose * Y)⁻¹.trace = ridgeCost U I t :=
    Ridge.column_ridge_trace U I hI (by decide) ht
  rw [hsmall]
  have hn : 2 ≤ n := hI ▸ (by simpa using I.card_le_univ : I.card ≤ n)
  congr 2
  simp only [Fintype.card_coe, card_compl, Fintype.card_fin, hI, Nat.cast_sub hn, Nat.cast_ofNat]
  ring


/-- The physical maximization uses the same Parseval frames in both games. -/
theorem complement_orientation_minimum {n : ℕ} (e : Fin 2 ↪ Fin n) (O : Square n)
    (hO : Orthogonal O) {t : ℝ} (ht : 0 < t) :
    sInf {r | ∃ I : Finset (Fin n), I.card = 2 ∧ r = residual (orientation (complementSpectrum e t) O) I} =
    ((n:ℝ)-4)/(1+t) + ridgeMinimum (O.submatrix id e) t := by
  let U := O.submatrix id e
  let c := ((n:ℝ)-4)/(1+t)
  let s := {r | ∃ I : Finset (Fin n), I.card = 2 ∧ r = ridgeCost U I t}
  obtain ⟨I,hI,_⟩ := ProjectorLimit.parseval_hasBasis U (compressed_orthogonal_parseval e O hO)
  have hne : s.Nonempty := ⟨_,I,hI,rfl⟩
  have hfin : s.Finite := (Set.finite_range (fun I : Finset (Fin n) => ridgeCost U I t)).subset
    (by rintro r ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  have heq : {r | ∃ I : Finset (Fin n), I.card = 2 ∧ r = residual (orientation (complementSpectrum e t) O) I} =
      (OrderIso.addLeft c) '' s := by
    ext r
    constructor
    · rintro ⟨J,hJ,rfl⟩
      exact ⟨_,⟨J,hJ,rfl⟩,(complement_residual e O hO ht J hJ).symm⟩
    · rintro ⟨_,⟨J,hJ,rfl⟩,rfl⟩
      exact ⟨J,hJ,(complement_residual e O hO ht J hJ).symm⟩
  rw [heq, ← (OrderIso.addLeft c).map_csInf' hne hfin.bddBelow]
  rfl

theorem complement_numerator {n : ℕ} (e : Fin 2 ↪ Fin n) (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    x (complementSpectrum e t) 2 = ((n:ℝ)-4)/(1+t) + ridgeMaximum n 2 t := by
  let c := ((n:ℝ)-4)/(1+t)
  let s := {r | ∃ U : RMat n 2, Parseval U ∧ r = ridgeMinimum U t}
  obtain ⟨V,hV⟩ := ProjectorLimit.exists_parseval (n := n) (d := 2) (by omega)
  have hne : s.Nonempty := ⟨_,V,hV,rfl⟩
  have hb : BddAbove s := by
    refine ⟨(2:ℝ)*((n:ℝ)-2+1), ?_⟩
    rintro _ ⟨U,hU,rfl⟩
    apply le_trans _ (Ridge.basisCost_upper U hU (by decide) (by omega))
    have hh := ProjectorLimit.ridgeMinimum_le (ProjectorLimit.parseval_hasBasis U hU) ht
    simpa [ridgeMinimum, ProjectorLimit.ridgeMinimum, ProjectorLimit.costSet, ridgeCost,
      ProjectorLimit.ridgeCost] using hh
  unfold x
  have heq : {r | ∃ O : Square n, Orthogonal O ∧ r =
      sInf {v | ∃ I : Finset (Fin n), I.card = 2 ∧ v = residual (orientation (complementSpectrum e t) O) I}} =
      (OrderIso.addLeft c) '' s := by
    ext r
    constructor
    · rintro ⟨O,hO,rfl⟩
      exact ⟨_,⟨O.submatrix id e,compressed_orthogonal_parseval e O hO,rfl⟩,
        (complement_orientation_minimum e O hO ht).symm⟩
    · rintro ⟨_,⟨U,hU,rfl⟩,rfl⟩
      obtain ⟨O,hO,ho⟩ := extend_parseval e U hU
      have hOU : O.submatrix id e = U := by ext i j; exact ho i j
      refine ⟨O,hO,?_⟩
      rw [complement_orientation_minimum e O hO ht, hOU]
      rfl
  rw [heq, ← (OrderIso.addLeft c).map_csSup' hne hb]
  rfl

end VolumePaper.Model
