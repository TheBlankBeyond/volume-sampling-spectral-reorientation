import VolumePaper.FixedEndEffectiveFlat
import VolumePaper.FixedEndEffectiveSearch
import VolumePaper.FixedEndInverseFlatLimit

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Each admissible finite frame has a distinct word no more expensive than
the finite virtual value. -/
theorem finite_value_word {r n k : ℕ} (kn : k≤n) (F : RMat k r → ℝ) (cap : ℝ)
    (bound : ∀ X,F X≤cap) (V : RMat n r) (hv : Vᵀ*V=(n:ℝ) • (1:Square r)) :
    ∃ e : Fin k ↪ Fin n,F (V.submatrix e id)≤finiteVirtualValue n F := by
  let S := {z : ℝ | ∃ U : RMat n r,Uᵀ*U=(n:ℝ) • (1:Square r) ∧
    ∀ e : Fin k ↪ Fin n,z≤F (U.submatrix e id)}
  have bd : BddAbove S := by
    refine ⟨cap,?_⟩
    rintro z ⟨U,hu,low⟩
    exact (low (Fin.castLEEmb kn)).trans (bound _)
  let R := Set.range (fun e : Fin k ↪ Fin n => F (V.submatrix e id))
  have fin : R.Finite := Set.finite_range _
  have non : R.Nonempty := ⟨_,Fin.castLEEmb kn,rfl⟩
  obtain ⟨e,he⟩ := non.csInf_mem fin
  refine ⟨e,?_⟩
  change F (V.submatrix e id)=sInf R at he
  rw [he]
  exact le_csSup bd ⟨V,hv,fun e => csInf_le fin.bddBelow ⟨e,rfl⟩⟩

private theorem flat_frame_covariance {r b : ℕ} (O : Square (r+b)) (ho : Orthogonal O) :
    let U := O.submatrix id (Fin.castAdd b)
    let V := Real.sqrt ((r+b:ℕ):ℝ) • U
    Vᵀ*V=((r+b:ℕ):ℝ) • (1:Square r) := by
  have pu := compressed_orthogonal_parseval (Fin.castAddEmb b) O ho
  dsimp only
  simp only [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact congrArg (fun A : Square r => ((r+b:ℕ):ℝ) • A) pu

theorem effective_direct_flat_value {r b k : ℕ} (hb : 0<b) (hk : k≤r+b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) :
    x (inverseFlatSpectrum a b 1) k≤1+(((r+b:ℕ):ℝ)/(b:ℝ))*
      finiteVirtualValue (r+b) (directRidge (k:=k) (diagonal a)⁻¹) := by
  let D := (diagonal a)⁻¹
  have dp : D.PosDef := (posDef_diagonal_iff.mpr ha).inv
  obtain ⟨O,ho,J,hJ,eq,low⟩ := universal_maximin_attained hk _ (inverse_flat_positive a ha 1 one_pos hb)
  let V := Real.sqrt ((r+b:ℕ):ℝ) • O.submatrix id (Fin.castAdd b)
  obtain ⟨f,hf⟩ := finite_value_word hk (directRidge D) D⁻¹.trace
    (fun X => (direct_ridge_bounds D dp X).2) V (flat_frame_covariance O ho)
  obtain ⟨I,card,word⟩ := effective_direct_flat_word hb hk a ha O ho f
  exact (eq ▸ low I card).trans (word.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hf (by positivity : 0≤((r+b:ℕ):ℝ)/(b:ℝ))) 1))

theorem effective_inverse_flat_value {r b k : ℕ} (hb : 0<b) (hk : k≤r+b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (ε : ℝ) (hε : 0≤ε) (h1 : ε<1)
    (small : ∀ j,(1:ℝ)/(b:ℝ)≤ε*a j) (ratio : ((r+b:ℕ):ℝ)*(1/(b:ℝ))≤1+ε) :
    x (fun j => (inverseFlatSpectrum a b 1 j)⁻¹) (r+b-k)/((r+b:ℕ):ℝ)≤
      finiteVirtualValue (r+b) (inverseRidge (k:=k) 1 (diagonal (fun j => Real.sqrt (a j))))/(1-ε) := by
  let w := inverseFlatSpectrum a b 1
  let B := diagonal (fun j => Real.sqrt (a j))
  have wp := inverse_flat_positive a ha 1 one_pos hb
  obtain ⟨O,ho,J,hJ,eq,low⟩ := universal_maximin_attained (Nat.sub_le (r+b) k) (fun j => (w j)⁻¹)
    (fun j => inv_pos.mpr (wp j))
  let V := Real.sqrt ((r+b:ℕ):ℝ) • O.submatrix id (Fin.castAdd b)
  have bound (X : RMat k r) : inverseRidge 1 B X≤(k:ℝ) := by
    let Y := X*B
    have p : (1:Square k).PosDef := Matrix.PosDef.one
    have ps := Matrix.posSemidef_self_mul_conjTranspose Y
    have q : ((1:Square k)+Y*Yᵀ).PosDef := p.add_posSemidef ps
    simpa only [inverseRidge,one_smul,inv_one,Matrix.trace_one,Fintype.card_fin] using
      PairEnd.trace_inv_antitone ((1:Square k)+Y*Yᵀ) 1 q p (by simpa using ps)
  obtain ⟨e,word⟩ := finite_value_word hk (inverseRidge 1 B) k bound V (flat_frame_covariance O ho)
  let I := univ.map e
  have card : I.card=k := by simp [I]
  let f : Fin k ≃ I := Equiv.ofBijective (fun j => ⟨e j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩)
    ⟨fun x y h => e.injective (congrArg (fun z : I => z.val) h),fun z => by
      obtain ⟨j,_,hj⟩ := mem_map.mp z.property
      exact ⟨j,Subtype.ext hj⟩⟩
  have phys := inverse_flat_residual_compare hb a ha 1 one_pos ε hε h1 small (by simpa using ratio) O ho I f
  have ic : Iᶜ.card=r+b-k := by rw [card_compl,Fintype.card_fin,card]
  exact (div_le_div_of_nonneg_right (eq ▸ low _ ic) (Nat.cast_nonneg _)).trans
    (phys.2.trans (div_le_div_of_nonneg_right word (sub_nonneg.mpr h1.le)))

end
end VolumePaper.FixedEnd

