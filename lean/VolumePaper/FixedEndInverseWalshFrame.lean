import VolumePaper.FixedEndInverseWalshSpace

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

def binarySign (t : ZMod 2) : ℝ := if t=0 then 1 else -1

private theorem binary_sign_add (x y : ZMod 2) : binarySign (x+y)=binarySign x*binarySign y := by
  have bit (t : ZMod 2) : t=0 ∨ t=1 := by fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> norm_num [binarySign,show (1:ZMod 2)+1=0 from rfl] <;> rfl

def walshSign {a : ℕ} (u v : BinaryCube a) := binarySign (∑ j,u j*v j)

theorem walsh_sign_sq {a : ℕ} (u v : BinaryCube a) : (walshSign u v)^2=1 := by
  unfold walshSign binarySign
  split <;> norm_num

theorem walsh_sign_add {a : ℕ} (u x y : BinaryCube a) :
    walshSign u (x+y)=walshSign u x*walshSign u y := by
  simp only [walshSign,Pi.add_apply,mul_add,sum_add_distrib,binary_sign_add]

theorem walsh_sign_comm {a : ℕ} (u v : BinaryCube a) : walshSign u v=walshSign v u := by
  simp [walshSign,mul_comm]

theorem walsh_sign_separates {a : ℕ} (u v : BinaryCube a) (hu : u≠v) :
    ∃ x,walshSign u x*walshSign v x≠1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  refine ⟨Pi.single j 1,?_⟩
  have eq (z : BinaryCube a) : walshSign z (Pi.single j 1)=binarySign (z j) := by
    unfold walshSign
    simp [Pi.single_apply,mul_ite]
  rw [eq,eq]
  have casesBit (t : ZMod 2) : t=0 ∨ t=1 := by
    fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases casesBit (u j) with u0|u1 <;> rcases casesBit (v j) with v0|v1 <;> simp_all [binarySign] <;> norm_num

theorem walsh_cross_add {a : ℕ} (u v x y : BinaryCube a) :
    walshSign u (x+y)*walshSign v (x+y)=
      (walshSign u x*walshSign v x)*(walshSign u y*walshSign v y) := by
  rw [walsh_sign_add,walsh_sign_add]; ring

/-- A reordered real Walsh frame has exactly orthonormal columns, with
every squared entry equal to the reciprocal physical size. -/
theorem walsh_frame {N a : ℕ} (hN : 0<N)
    (R E : Fin N ≃ BinaryCube a) :
    let O : Square N := fun i j => walshSign (R i) (E j)/Real.sqrt (N:ℝ)
    Orthogonal O ∧ ∀ i j,(O i j)^2=(N:ℝ)⁻¹ := by
  let O : Square N := fun i j => walshSign (R i) (E j)/Real.sqrt (N:ℝ)
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have sq (i j : Fin N) : (O i j)^2=(N:ℝ)⁻¹ := by
    simp [O,div_pow,walsh_sign_sq,Real.sq_sqrt npos.le,one_div]
  refine ⟨?_,sq⟩
  ext i j
  rw [Matrix.mul_apply]
  by_cases eq : i=j
  · subst j
    change (∑ l,O l i*O l i)=_
    simp only [←pow_two,sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ npos.ne',Matrix.one_apply_eq]
  · have cross := sign_character_sum (fun x => walshSign (E i) x*walshSign (E j) x)
      (walsh_cross_add (E i) (E j)) (walsh_sign_separates (E i) (E j) (E.injective.ne eq))
    have sumR := Equiv.sum_comp R (fun x => walshSign (E i) x*walshSign (E j) x)
    simp only [Matrix.transpose_apply,Matrix.one_apply_ne eq,O,div_mul_div_comm,
      Real.mul_self_sqrt npos.le,←Finset.sum_div]
    rw [show (∑ l,walshSign (R l) (E i)*walshSign (R l) (E j))=0 by
      simpa only [walsh_sign_comm (E i),walsh_sign_comm (E j)] using sumR.trans cross,zero_div]

end
end VolumePaper.FixedEnd

