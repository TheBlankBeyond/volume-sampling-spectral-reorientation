import VolumePaper.FixedEndInverseWalshCube

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

private theorem fullPrefix {N : ℕ} {A : Type*} [Fintype A] (E : Fin N ≃ A) (φ : A → ℝ)
    (j : ℕ) (h : N≤j) : characterPrefix E φ j=∑ x,φ x := by
  have all (i : Fin N) : i.val<j := i.isLt.trans_le h
  simp only [characterPrefix,all,if_true]
  exact Equiv.sum_comp E φ

private theorem absPrefix {N : ℕ} {A : Type*} (E : Fin N ≃ A) (φ : A → ℝ)
    (hb : ∀ x,(φ x)^2=1) (j : ℕ) : |characterPrefix E φ j|≤N := by
  apply (abs_sum_le_sum_abs _ _).trans
  have bound (i : Fin N) : |if i.val<j then φ (E i) else 0|≤1 := by
    split_ifs
    · apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs,hb,one_pow]
    · norm_num
  simpa using sum_le_sum (s:=univ) (fun i _ => bound i)

/-- A single nested order of Walsh columns gives every nontrivial off-diagonal
character a lower prefix slope 1/√(2^b) and offset (2^b)²+2^b,
uniformly in the dyadic matrix dimension. -/
theorem dyadic_character_prefix (a b : ℕ) :
    ∃ E : Fin (2^a) ≃ BinaryCube a,E ⟨0,by positivity⟩=0 ∧ ∀ (χ : BinaryCube a → ℝ),
      (∀ x y,χ (x+y)=χ x*χ y) → (∀ x,(χ x)^2=1) → ∀ j : ℕ,
      -(((2:ℝ)^b)^2+2^b)-(j:ℝ)/Real.sqrt ((2:ℝ)^b)≤characterPrefix E χ j := by
  let C := ((2:ℝ)^b)^2+2^b
  let R := Real.sqrt ((2:ℝ)^b)
  have cp : 0≤C := by dsimp [C]; positivity
  have rp : 0<R := by dsimp [R]; positivity
  induction a with
  | zero =>
    have card : Fintype.card (BinaryCube 0)=2^0 := by simp [BinaryCube]
    let E := (Fintype.equivFinOfCardEq card).symm
    refine ⟨E,Subsingleton.elim _ _,fun χ hadd hsgn j => ?_⟩
    have bound := (abs_le.mp (absPrefix E χ hsgn j)).1
    have ge : 1≤(2:ℝ)^b := one_le_pow₀ (by norm_num)
    have big : 1≤C := by dsimp [C]; linarith only [ge,sq_nonneg ((2:ℝ)^b)]
    change -C-(j:ℝ)/R≤_
    simp only [pow_zero,Nat.cast_one] at bound
    linarith only [bound,big,div_nonneg (Nat.cast_nonneg j) rp.le]
  | succ a ih =>
    obtain ⟨E,E0,hE⟩ := ih
    obtain ⟨H,hH⟩ := bounded_character_prefix (a:=a) (b:=b)
    let N := 2^a
    have size : 2^(a+1)=N+N := by simp [N,pow_succ,Nat.mul_two]
    refine ⟨(finCongr size).trans (joinCube E H),?_,?_⟩
    · let z : Fin N := ⟨0,by dsimp [N]; positivity⟩
      change joinCube E H (Fin.castAdd N z)=0
      have pos : joinCube E H (Fin.castAdd N z)=Fin.cons 0 (E z) := by
        dsimp only [N,z]
        simp only [joinCube,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
        rfl
      rw [pos,show E z=0 from E0]
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    intro χ hadd hsgn j
    let φ (x : BinaryCube a) := χ (Fin.cons 0 x)
    let d := χ (Fin.cons (1:ZMod 2) (0:BinaryCube a))
    have addφ x y : φ (x+y)=φ x*φ y := by
      have eq : Fin.cons (0:ZMod 2) (x+y)=(Fin.cons 0 x : BinaryCube (a+1))+(Fin.cons 0 y : BinaryCube (a+1)) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      change χ _=_
      rw [eq]
      exact hadd _ _
    have signφ x : (φ x)^2=1 := hsgn _
    have signD : d^2=1 := hsgn _
    have split (x : BinaryCube a) : χ (Fin.cons 1 x)=d*φ x := by
      have eq : Fin.cons (1:ZMod 2) x=(Fin.cons 1 (0:BinaryCube a) : BinaryCube (a+1))+(Fin.cons 0 x : BinaryCube (a+1)) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      change χ _=_
      rw [eq]
      exact hadd _ _
    rw [character_prefix_reindex,join_cube_prefix]
    change -C-(j:ℝ)/R≤characterPrefix E φ j+_
    by_cases small : j≤N
    · have sub : j-N=0 := Nat.sub_eq_zero_of_le small
      simp only [sub,characterPrefix,Nat.not_lt_zero,if_false,sum_const_zero,add_zero]
      exact hE φ addφ signφ j
    · have nj : N≤j := le_of_lt (lt_of_not_ge small)
      rw [fullPrefix E φ j nj]
      by_cases trivial : ∀ x,φ x=1
      · simp only [trivial,sum_const,card_univ,nsmul_eq_mul,mul_one]
        have card : (Fintype.card (BinaryCube a):ℝ)=(N:ℝ) := by simp [BinaryCube,N,ZMod.card]
        rw [card]
        have bound := (abs_le.mp (absPrefix H (fun x => χ (Fin.cons 1 x)) (fun x => hsgn _) (j-2^a))).1
        change -(N:ℝ)≤_ at bound
        linarith only [bound,cp,div_nonneg (Nat.cast_nonneg j) rp.le]
      · obtain ⟨v,hv⟩ := not_forall.mp trivial
        rw [sign_character_sum φ addφ ⟨v,hv⟩,zero_add]
        have scale : characterPrefix H (fun x => χ (Fin.cons 1 x)) (j-2^a)=d*characterPrefix H φ (j-2^a) := by
          simp only [characterPrefix,Finset.mul_sum,split,mul_ite,mul_zero]
        rw [scale]
        have hd : |d|=1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,signD,one_pow])
        have bound := hH φ addφ signφ ⟨v,hv⟩ (j-2^a)
        have absB : |d*characterPrefix H φ (j-2^a)|≤C+(N:ℝ)/R := by
          rw [abs_mul,hd,one_mul]
          simpa [N,C,R] using bound
        have nle : (N:ℝ)/R≤j/R := div_le_div_of_nonneg_right (by exact_mod_cast nj) rp.le
        linarith only [(abs_le.mp absB).1,nle]

end
end VolumePaper.FixedEnd

