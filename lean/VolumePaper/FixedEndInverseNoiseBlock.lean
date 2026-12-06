import VolumePaper.FixedEndInverseWalshDyadic
import VolumePaper.FixedEndInverseWalshFrame
import VolumePaper.FixedEndInverseWalshSum

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- A physical dyadic noise block, with the exact prescribed nonconstant
spectrum, constant null eigenvector and exact diagonal. The leading input
weight is an auxiliary ceiling and is removed from the spectrum. -/
theorem dyadic_inverse_noise_block (a b : ℕ)
    (t : Fin (2^a) → ℝ) (ht : ∀ i,0≤t i) (hd : Antitone t) :
    let n := 2^a
    let z : Fin n := ⟨0,by dsimp [n]; positivity⟩
    let w (i : Fin n) := if i=z then 0 else t i
    let C := ((2:ℝ)^b)^2+2^b
    let f := (Real.sqrt ((2:ℝ)^b))⁻¹
    ∃ O : Square n,Orthogonal O ∧ (∀ i,O i z=(Real.sqrt n)⁻¹) ∧
      (∀ i,(n:ℝ)*orientation w O i i=∑ x,w x) ∧
      ∀ i j,-(C+1+f)*t z-f*(∑ x,w x)≤(n:ℝ)*orientation w O i j := by
  let n := 2^a
  have hn : 0<n := by dsimp [n]; positivity
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  let z : Fin n := ⟨0,hn⟩
  let w (i : Fin n) := if i=z then 0 else t i
  let C := ((2:ℝ)^b)^2+2^b
  let f := (Real.sqrt ((2:ℝ)^b))⁻¹
  obtain ⟨E,e0,ord⟩ := dyadic_character_prefix a b
  let O : Square n := fun i j => walshSign (E i) (E j)/Real.sqrt (n:ℝ)
  obtain ⟨ho,hs⟩ := walsh_frame hn E E
  have d0 (i : Fin n) : O i z=(Real.sqrt (n:ℝ))⁻¹ := by
    simp [O,show E z=0 from e0,walshSign,binarySign,one_div]
  have entries (i j : Fin n) : (n:ℝ)*orientation w O i j=
      ∑ l,w l*(walshSign (E i) (E l)*walshSign (E j) (E l)) := by
    rw [PairTail.pairtail_orient_entry,Finset.mul_sum]
    apply sum_congr rfl
    intro l _
    simp only [O]
    field_simp [(Real.sqrt_pos.mpr nr).ne']
    rw [Real.sq_sqrt nr.le]
    ring
  refine ⟨O,ho,d0,fun i => ?_,fun i j => ?_⟩
  · rw [entries]
    change (∑ l,w l*(walshSign (E i) (E l)*walshSign (E i) (E l)))=∑ l,w l
    simp only [←pow_two,walsh_sign_sq,mul_one]
  · let χ := fun x => walshSign (E i) x*walshSign (E j) x
    have sc x : (χ x)^2=1 := by simp [χ,mul_pow,walsh_sign_sq]
    have pp (l : ℕ) : -C-f*(l:ℝ)≤characterPrefix E χ l := by
      simpa [C,f,div_eq_inv_mul] using ord χ (walsh_cross_add (E i) (E j)) sc l
    have B := finite_weighted_character_bound hn E χ t ht hd C f pp
    have diff (x : Fin n) : t x=w x+(if x=z then t z else 0) := by by_cases h : x=z <;> simp [w,h]
    have score : (∑ x,t x*χ (E x))=(∑ x,w x*χ (E x))+t z := by
      conv_lhs => congr; rfl; ext x; rw [diff x,add_mul]
      rw [sum_add_distrib]
      congr 1
      rw [sum_eq_single z]
      · simp [χ,show E z=0 from e0,walshSign,binarySign]
      · intro x _ ne; rw [if_neg ne,zero_mul]
      · simp
    have mass : (∑ x,t x)=(∑ x,w x)+t z := by
      conv_lhs => congr; rfl; ext x; rw [diff x]
      simp [sum_add_distrib] <;> rfl
    rw [mass,score] at B
    rw [entries]
    change -(C+1+f)*t z-f*(∑ x,w x)≤∑ l,w l*χ (E l)
    linarith only [B]

end
end VolumePaper.FixedEnd

