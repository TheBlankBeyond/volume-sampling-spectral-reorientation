import VolumePaper.FixedEndEffectiveFrame
import VolumePaper.FixedEndEffectivePayoffs
import VolumePaper.FixedEndSpectralRows

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- The finite distinct-observation maximum-minimum, in its equivalent
downward-closed threshold description. -/
def finiteVirtualValue {r k : ℕ} (N : ℕ) (F : RMat k r → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ V : RMat N r,Vᵀ*V=(N:ℝ) • (1 : Square r) ∧
    ∀ t : Fin k ↪ Fin N,z≤F (V.submatrix t id)}

theorem normalized_frame_exists {r N : ℕ} (hr : r≤N) : ∃ V : RMat N r,Vᵀ*V=(N:ℝ) • (1 : Square r) := by
  let e := Fin.castLEEmb hr
  let U := (1 : Square N).submatrix id e
  have p : Parseval U := compressed_orthogonal_parseval e 1 (by simp [Orthogonal,Parseval])
  refine ⟨Real.sqrt (N:ℝ) • U,?_⟩
  simp only [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,←pow_two,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show Uᵀ*U=1 from p]

private theorem value_from_word_contraction {r k N n : ℕ} (rN : r≤N) (kn : k≤n) (nN : n≤N)
    (room : (r+1).choose 2<n) (F : RMat k r → ℝ) (cap : ℝ)
    (bounds : ∀ X,0≤F X ∧ F X≤cap)
    (stable : ∀ (X : RMat k r) (a : Fin k → ℝ) (_ : ∀ j,0≤a j ∧ a j≤1)
      (c : ℝ) (_ : 0<c) (_ : c≤1),c*F X≤F (fun i j => Real.sqrt c⁻¹*a i*X i j)) :
    (1-(((r+1).choose 2:ℕ):ℝ)/n)*finiteVirtualValue N F≤finiteVirtualValue n F := by
  let d := (r+1).choose 2
  let B := n-d
  let c := (B:ℝ)/n
  have np : 0<(n:ℝ) := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le _) room)
  have bp : 0<(B:ℝ) := by exact_mod_cast Nat.sub_pos_of_lt room
  have cp : 0<c := div_pos bp np
  have c1 : c≤1 := (div_le_one np).mpr (by exact_mod_cast (Nat.sub_le n d))
  have cEq : 1-(d:ℝ)/n=c := by
    dsimp [c,B]
    rw [Nat.cast_sub (le_of_lt room)]
    field_simp
    rfl
  change (1-(d:ℝ)/n)*_≤_
  rw [cEq,mul_comm c,←le_div_iff₀ cp]
  unfold finiteVirtualValue
  apply csSup_le
  · obtain ⟨V,hV⟩ := normalized_frame_exists rN
    exact ⟨0,V,hV,fun t => (bounds _).1⟩
  · rintro z ⟨V,hV,score⟩
    apply (le_div_iff₀ cp).mpr
    rw [mul_comm z]
    apply le_csSup
    · refine ⟨cap,?_⟩
      rintro y ⟨W,hW,yy⟩
      exact (yy (Fin.castLEEmb kn)).trans (bounds _).2
    · obtain ⟨e,a,W,wa,cov,eq⟩ := thin_virtual_frame nN room V hV
      refine ⟨W,cov,fun t => ?_⟩
      let X := V.submatrix (t.trans e) id
      have comp := stable X (fun i => a (t i)) (fun i => wa _) c cp c1
      have ce : c⁻¹=(n:ℝ)/(B:ℝ) := by simp [c]
      have same : W.submatrix t id=(fun i j => Real.sqrt c⁻¹*a (t i)*X i j : RMat k r) := by
        ext i j
        rw [Matrix.submatrix_apply,eq,ce]
        rfl
      rw [same]
      exact (mul_le_mul_of_nonneg_left (score (t.trans e)) cp.le).trans comp

/-- The uniform all-larger-dimensions thinning comparison for BOTH fixed
virtual games of Corollary 11.2, with the printed common factor. -/
theorem finite_virtual_thinning {r k N n : ℕ} (rN : r≤N) (kn : k≤n) (nN : n≤N)
    (room : (r+1).choose 2<n) (D B : Square r) (pd : D.PosDef) (s : ℝ) (hs : 0<s) :
    let c := 1-(((r+1).choose 2:ℕ):ℝ)/n
    c*finiteVirtualValue N (fun X : RMat k r => (D+Xᵀ*X)⁻¹.trace)≤
      finiteVirtualValue n (fun X : RMat k r => (D+Xᵀ*X)⁻¹.trace) ∧
    c*finiteVirtualValue N (inverseRidge (k:=k) s B)≤finiteVirtualValue n (inverseRidge (k:=k) s B) := by
  constructor
  · apply value_from_word_contraction rN kn nN room _ D⁻¹.trace
    · intro X
      have gp := Matrix.posSemidef_conjTranspose_mul_self X
      have pp : (D+Xᵀ*X).PosDef := pd.add_posSemidef gp
      exact ⟨pp.inv.posSemidef.trace_nonneg,PairEnd.trace_inv_antitone _ _ pp pd (by simpa using gp)⟩
    · exact direct_thinned_word D pd
  · apply value_from_word_contraction rN kn nN room _ ((k:ℝ)/s)
    · intro X
      let Y := X*B
      let M := s • (1 : Square k)+Y*Yᵀ
      have p : (s • (1 : Square k)).PosDef := Matrix.PosDef.one.smul hs
      have g := Matrix.posSemidef_self_mul_conjTranspose Y
      have q : M.PosDef := p.add_posSemidef g
      have hi := PairEnd.trace_inv_antitone M (s • (1 : Square k)) q p (by simpa [M] using g)
      rw [inv_smul_real _ hs.ne' (by simp),inv_one,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at hi
      exact ⟨q.inv.posSemidef.trace_nonneg,by simpa only [div_eq_inv_mul] using hi⟩
    · exact inverse_thinned_word s hs B

end
end VolumePaper.FixedEnd

