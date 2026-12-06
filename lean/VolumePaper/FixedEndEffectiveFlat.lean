import VolumePaper.FixedEndEffectiveDirect
import VolumePaper.FixedEndInverseFlatPhysical
import VolumePaper.FixedEndTuples

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Explicit upper comparison with a single virtual word for a physical
unit-dust direct flat trial. The coefficient (r+b)/b is uniform in the
orientation and in the word, including high-leverage rows. -/
theorem effective_direct_flat_word {r b k : ℕ} (hb : 0<b) (hk : k≤r+b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (O : Square (r+b)) (ho : Orthogonal O)
    (f : Fin k ↪ Fin (r+b)) :
    let U := O.submatrix id (Fin.castAdd b)
    let V := Real.sqrt ((r+b:ℕ):ℝ) • U
    ∃ I : Finset (Fin (r+b)), I.card=k ∧
      residual (orientation (inverseFlatSpectrum a b 1) O) I≤
        1+(((r+b:ℕ):ℝ)/(b:ℝ))*directRidge ((diagonal a)⁻¹) (V.submatrix f id) := by
  let n := r+b
  let N := (n:ℝ)
  let σ := (b:ℝ)⁻¹
  let U := O.submatrix id (Fin.castAdd b)
  let A := diagonal a
  let T := orientation (inverseFlatSpectrum (fun _ : Fin r => 0) b 1) O
  let K := orientation (inverseFlatSpectrum a b 1) O
  have bp : 0<(b:ℝ) := by exact_mod_cast hb
  have np : 0<N := by dsimp only [N]; exact_mod_cast (show 0<n by dsimp [n]; omega)
  have sp : 0<σ := inv_pos.mpr bp
  have ap : A.PosDef := posDef_diagonal_iff.mpr ha
  have kp : K.PosDef := orientation_posDef _ (inverse_flat_positive a ha 1 one_pos hb) O ho
  have up : Uᵀ*U=1 := compressed_orthogonal_parseval (Fin.castAddEmb b) O ho
  have dz (v : Fin r → ℝ) : diagonal (fun j => v j-1/(b:ℝ))=diagonal v-σ • (1:Square r) := by
    ext i j; by_cases h : i=j <;> simp [h,one_div,σ]
  have dec (v : Fin r → ℝ) : orientation (inverseFlatSpectrum v b 1) O=
      σ • (1 : Square (r+b))+U*diagonal v*Uᵀ-σ • (U*Uᵀ) := by
    rw [inverse_flat_noise_decomposition v 1 O ho,dz]
    simp only [U,σ,one_div,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    abel
  have tid : T=σ • (1:Square (r+b))-σ • (U*Uᵀ) := by
    simpa only [diagonal_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero] using dec (fun _ => 0)
  have decomp : K=U*A*Uᵀ+T := by
    rw [show K=orientation (inverseFlatSpectrum a b 1) O from rfl,dec,tid]
    dsimp only [A]; abel
  have ts : Tᵀ=T := by rw [tid]; simp only [transpose_sub,transpose_smul,transpose_one,transpose_mul,transpose_transpose]
  have tu : T*U=0 := by
    rw [tid]; simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,up,Matrix.mul_one,sub_self]
  have tr : T.trace=1 := by
    rw [show T=orientation _ O from rfl,universal_trace_orientation _ O ho,Fin.sum_univ_add]
    simp [inverseFlatSpectrum,bp.ne']
  let G := σ • (1:Square k)
  have gp : G.PosDef := Matrix.PosDef.one.smul sp
  have diff : (G-T.submatrix f f).PosSemidef := by
    have gap : (σ • (1:Square (r+b))-T).PosSemidef := by
      rw [tid,sub_sub_cancel]
      exact (Matrix.posSemidef_self_mul_conjTranspose U).smul sp.le
    convert gap.submatrix f using 1
    ext i j
    simp [G,Matrix.one_apply,f.injective.eq_iff]
  obtain ⟨I,card,_,ub⟩ := repeated_physical_spike_upper hk kp U A ap decomp up ts tu f G gp diff
  let X := U.submatrix f id
  let c := (b:ℝ)/N
  have cp : 0<c := div_pos bp np
  have c1 : c≤1 := (div_le_one np).mpr (by dsimp only [N]; exact_mod_cast (show b≤n by dsimp [n]; omega))
  let P := A⁻¹+(b:ℝ) • (Xᵀ*X)
  let Q := A⁻¹+N • (Xᵀ*X)
  have ps := Matrix.posSemidef_conjTranspose_mul_self X
  have pp : P.PosDef := ap.inv.add_posSemidef (ps.smul bp.le)
  have qp : Q.PosDef := ap.inv.add_posSemidef (ps.smul np.le)
  have gg : (P-c • Q).PosSemidef := by
    have eq : P-c • Q=(1-c) • A⁻¹ := by
      simp only [P,Q,smul_add,smul_smul,show c*N=(b:ℝ) from div_mul_cancel₀ _ np.ne',sub_smul,one_smul]
      abel
    rw [eq]; exact ap.inv.posSemidef.smul (sub_nonneg.mpr c1)
  have cmp := PairEnd.trace_inv_antitone P (c • Q) pp (qp.smul cp) gg
  rw [inv_smul_real Q cp.ne' qp.det_pos.ne',trace_smul,smul_eq_mul] at cmp
  have ph : A⁻¹+Xᵀ*G⁻¹*X=P := by
    rw [show G=σ • (1:Square k) from rfl,inv_smul_real _ sp.ne' (by simp),inv_one]
    simp only [P,σ,inv_inv,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [tr,show U.submatrix f id=X from rfl,ph] at ub
  refine ⟨I,card,ub.trans (add_le_add_right ?_ 1)⟩
  change P⁻¹.trace≤(N/(b:ℝ))*directRidge A⁻¹ (Real.sqrt N • X)
  simpa only [c,inv_div,directRidge,Q,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt np.le] using cmp

end
end VolumePaper.FixedEnd

