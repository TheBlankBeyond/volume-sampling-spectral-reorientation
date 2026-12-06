import VolumePaper.MultiEndDirectComplement
import VolumePaper.MultiEndDirectBridgeTrace
import VolumePaper.MultiEndDirectRawLabels
import VolumePaper.MultiEndHaarSharedRotation

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators ENNReal

theorem shared_rotation_fixed_rank {ι : Type*} [Fintype ι] {b L : ℕ} (lp : 0<L) (fit : L≤b)
    (w : Fin b→ℝ) (A : ι→Square b) (ps : ∀j,(A j).PosSemidef)
    {m c δ : ℝ} (mp : 0<m) (cp : 0<c) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤c) (mc : ∀j i,(ps j).isHermitian.eigenvalues i≤m)
    (mass : 0<∑i,w i) (rank : ∀j,(L:ℝ)*m≤(δ/2)*(A j).trace)
    (budget : (Fintype.card ι:ℝ≥0∞)*((b.choose L : ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    ∃O : RealOrthogonal b,∀j,((1-δ)*(∑i,w i)/b)*(A j).trace <
      weightedGram w (O.valᵀ*A j*O.val) := by
  obtain ⟨s,eq⟩ : ∃s,b=s+L := ⟨b-L,(Nat.sub_add_cancel fit).symm⟩
  subst b
  exact shared_anisotropic_rotation s L lp w A ps mp cp dp ds wn wc mc mass rank budget

/-- Rotate the original positive bridge eigenvalues inside the complement
of the chosen simultaneous Haar frame. This rotation leaves its protected
nonbridge row tests intact. -/
theorem direct_bridge_rotation {ι : Type*} [Fintype ι] {N r b L q₀ : ℕ} (np : 0<N)
    (lp : 0<L) (fit : L≤b) (α : (Fin r⊕Fin b)≃Fin N) (O : Square N) (ort : Orthogonal O)
    (U : RMat N r) (W : RMat N b) (head : ∀i j,O i (α (.inl j))=U i j)
    (bridge : ∀i j,O i (α (.inr j))=W i j) (q : ι→ℕ) (f : ∀j,Fin (q j) ↪ Fin N)
    (room : ∀j,q₀≤q j) (w : Fin b→ℝ) {u H c δ : ℝ} (up : 0<u) (cp : 0<c)
    (dp : 0<δ) (ds : δ<1) (wn : ∀i,0≤w i) (wc : ∀i,w i≤c) (mass : 0<∑i,w i)
    (raw : U∉someHaarMinor (q:=q₀) u H) (rank : (L:ℝ)*u⁻¹≤(δ/2)*(H-1))
    (budget : (Fintype.card ι:ℝ≥0∞)*((b.choose L : ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    ∃Z : RealOrthogonal b,∀j,
      let R := U.submatrix (f j) id
      let C := W.submatrix (f j) id
      let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (q j)))⁻¹
      ((1-δ)*(∑i,w i)/b)*(H-1)<weightedGram w (Z.valᵀ*(Cᵀ*A*C)*Z.val) := by
  let R (j) := U.submatrix (f j) id
  let C (j) := W.submatrix (f j) id
  let A (j) := ((N:ℝ) • (R j*(R j)ᵀ)+u • (1 : Square (q j)))⁻¹
  let B (j) := (C j)ᵀ*A j*C j
  have props (j : ι) := direct_complement_rows α O ort U W head bridge (f j)
  have cert (j : ι) := direct_bridge_trace np (R j) (C j) (props j).1 (props j).2 up
  have ps (j : ι) : (B j).PosSemidef := (cert j).1.choose
  have mc (j i) : (ps j).isHermitian.eigenvalues i≤u⁻¹ := (cert j).1.choose_spec i
  have low (j : ι) : H-1≤(B j).trace := by
    have rawj := direct_raw_labels np (room j) U (f j) up raw
    have qn := Fintype.card_le_of_injective _ (f j).injective
    have nr : 0<(N:ℝ) := by exact_mod_cast np
    have small : (q j:ℝ)/N≤1 := (div_le_one nr).mpr (by exact_mod_cast (show q j≤N by simpa using qn))
    have cert' := (cert j).2
    change (B j).trace=(1+u/N)*(A j).trace-(q j:ℝ)/N at cert'
    change H<(A j).trace at rawj
    have hh := div_nonneg up.le nr.le
    have pos : 0≤(A j).trace := by
      apply Matrix.PosSemidef.trace_nonneg
      apply Matrix.PosSemidef.inv
      apply Matrix.PosSemidef.add
      · exact (posSemidef_self_mul_conjTranspose (R j)).smul nr.le
      · exact Matrix.PosSemidef.one.smul up.le
    nlinarith only [rawj,cert',small,mul_nonneg hh pos]
  obtain ⟨Z,able⟩ := shared_rotation_fixed_rank lp fit w B ps (inv_pos.mpr up) cp dp ds wn wc mc mass
    (fun j=>rank.trans (mul_le_mul_of_nonneg_left (low j) (by positivity))) budget
  exact ⟨Z,fun j=>(mul_le_mul_of_nonneg_left (low j) (div_nonneg (mul_nonneg (sub_pos.mpr ds).le mass.le)
    (Nat.cast_nonneg _))).trans_lt (able j)⟩

#print axioms direct_bridge_rotation
end VolumePaper.MultiEnd
