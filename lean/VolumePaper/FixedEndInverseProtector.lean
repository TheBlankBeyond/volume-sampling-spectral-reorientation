import VolumePaper.FixedEndInverseNoiseBlock
import VolumePaper.FixedEndInverseWalshParameters

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The dyadic inverse-noise protector of Section 11, including its
manuscript ceiling. Axis 0 is the constant direction and the remaining
axes are assigned their prescribed eigenvalues in descending order. -/
theorem inverse_dyadic_protector (a : ℕ) (f : ℝ) (hf : 0<f) (h1 : f<1)
    (w : Fin (2^a) → ℝ) (hw : ∀ j,0≤w j) (w0 : w ⟨0,by positivity⟩=0)
    (A : ℝ) (hA : ∀ j,w j≤A)
    (hd : ∀ i j : Fin (2^a),0< i.val → i≤j → w j≤w i) :
    ∃ O : Square (2^a),Orthogonal O ∧ (∀ i,O i ⟨0,by positivity⟩=(Real.sqrt ((2:ℝ)^a))⁻¹) ∧
      (∀ i,(2:ℝ)^a*orientation w O i i=∑ x,w x) ∧
      ∀ i j,-(⌈(30/f)^4⌉₊:ℝ)*A-f*(∑ x,w x)≤(2:ℝ)^a*orientation w O i j := by
  obtain ⟨b,hf',hC⟩ := field_discrepancy_parameters f hf h1
  let z : Fin (2^a) := ⟨0,by positivity⟩
  let t (i : Fin (2^a)) := if i=z then A else w i
  have pA : 0≤A := (hw z).trans (hA z)
  have tp i : 0≤t i := by dsimp [t]; split <;> first | exact pA | exact hw _
  have dec : Antitone t := by
    intro i j hij
    by_cases h : i=z
    · subst i
      simp [t,apply_ite (fun x => x≤A),hA]
    · have ip : 0< i.val := by
        by_contra hh
        exact h (Fin.ext (by have : z.val=0 := rfl; omega))
      have jp : j≠z := by
        rintro rfl
        exact (Nat.not_lt_of_ge (show i.val≤0 from hij)) ip
      simpa [t,h,jp] using hd i j ip hij
  obtain ⟨O,ho,hz,di,off⟩ := dyadic_inverse_noise_block a b t tp dec
  have ww : (fun i : Fin (2^a) => if i=z then 0 else t i)=w := by
    funext i
    by_cases eq : i=z
    · subst i; simpa [t] using w0.symm
    · simp [t,eq]
  change ∀ i,((2^a:ℕ):ℝ)*orientation (fun j => if j=z then 0 else t j) O i i=_ at di
  rw [ww] at di
  change ∀ i j,-_*t z-_*(_)≤((2^a:ℕ):ℝ)*orientation (fun j => if j=z then 0 else t j) O i j at off
  rw [ww,show t z=A by simp [t]] at off
  refine ⟨O,ho,by simpa using hz,by simpa using di,fun i j => ?_⟩
  have H := off i j
  simp only [Nat.cast_pow,Nat.cast_ofNat] at H
  have hm := mul_le_mul_of_nonneg_right hC pA
  have hn := mul_le_mul_of_nonneg_right hf' (sum_nonneg (s:=univ) (fun j _ => hw j))
  linarith only [hm,hn,H]

end
end VolumePaper.FixedEnd

