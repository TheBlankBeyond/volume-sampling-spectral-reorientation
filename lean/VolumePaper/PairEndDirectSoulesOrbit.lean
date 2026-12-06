import VolumePaper.PairEndDirectSoulesCov

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- The common two-block Soules orientation with its positive Perron vector,
the signed head contrast in both blocks, and the equalized diagonals of the
auxiliary covariance. The mass imbalance is controlled by the actual loads. -/
theorem soules_binary_orbit {n : ℕ} (d : Fin 2 → ℕ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin 2 ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (b A : ℝ) (bp : 0<b) (u : ∀i,Fin (d i) → ℝ) (up : ∀i j,0<u i j)
    (ord : ∀i,Antitone (Fin.cons b (u i) : Fin (d i+1) → ℝ))
    (mass : (∑i,∑j,u i j)=1) (spread : ∀i j,(∑k,u i k)≤(∑k,u j k)+A) :
    let v := fun j => (f.symm j).elim (fun _ => b) (fun q => u q.1 q.2)
    ∃ (O : Square n) (s t : ℝ),Orthogonal O ∧ 0<s ∧ 0<t ∧ s^2+t^2=1 ∧
      |s^2-t^2|≤A/(1+2*b) ∧
      (∀i,0<O i (f (.inl 0))) ∧ (∀i j,0≤orientation v O i j) ∧
      (∀i,orientation v O i i=(1+2*b)*(O i (f (.inl 0)))^2) ∧
      (∀a z,orientation v O (e ⟨0,a⟩) (e ⟨1,z⟩)=0) ∧
      (∀a,O (e ⟨0,a⟩) (f (.inl 1))/O (e ⟨0,a⟩) (f (.inl 0))=t/s) ∧
      (∀a,O (e ⟨1,a⟩) (f (.inl 1))/O (e ⟨1,a⟩) (f (.inl 0))= -s/t) := by
  let T (i : Fin 2) := ∑j,u i j
  let w (i : Fin 2) : Fin (d i+1) → ℝ := Fin.cons b (u i)
  have wp (i j) : 0<w i j := Fin.cases bp (fun k => up i k) j
  choose P hP pos nn diag using fun i => soules_equalized_block (d i) (w i) (wp i) (ord i)
  let D := 1+2*b
  have dp : 0<D := by dsimp [D]; positivity
  let s := Real.sqrt ((b+T 0)/D)
  let t := Real.sqrt ((b+T 1)/D)
  have tn i : 0≤T i := sum_nonneg (fun j _ => (up i j).le)
  have m : T 0+T 1=1 := by simpa only [Fin.sum_univ_two,T] using mass
  have q (i : Fin 2) : 0<(b+T i)/D := div_pos (add_pos_of_pos_of_nonneg bp (tn _)) dp
  have sp : 0<s := Real.sqrt_pos.mpr (q _)
  have tp : 0<t := Real.sqrt_pos.mpr (q _)
  have S : s^2=(b+T 0)/D := Real.sq_sqrt (q _).le
  have U : t^2=(b+T 1)/D := Real.sq_sqrt (q _).le
  have norm : s^2+t^2=1 := by rw [S,U,←add_div,div_eq_one_iff_eq dp.ne'];dsimp [D];linarith
  let V : Square 2 := !![s,t;t,-s]
  have hv : Orthogonal V := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      nlinarith only [norm]
  obtain ⟨O,ho,head,own,away⟩ := prescribed_pile_basis d e f P hP V hv
  obtain ⟨same,other⟩ := equal_signal_blocks d e f P V hv O head own away b u
  let v := fun j => (f.symm j).elim (fun _ => b) (fun q => u q.1 q.2)
  have sum i : (∑j,w i j)=b+T i := by simp only [w,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,T]
  refine ⟨O,s,t,ho,sp,tp,norm,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [S,U,←sub_div,abs_div,abs_of_pos dp]
    apply div_le_div_of_nonneg_right _ dp.le
    exact abs_le.mpr ⟨by linarith only [spread 1 0],by linarith only [spread 0 1]⟩
  · intro j
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective j
    rw [head]
    apply mul_pos (pos i a)
    fin_cases i <;> first | exact sp | exact tp
  · intro j k
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective j
    obtain ⟨⟨l,z⟩,rfl⟩ := e.surjective k
    by_cases eq : i=l
    · subst l; rw [same];exact nn i a z
    · rw [other i l eq]
  · intro j
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective j
    rw [same,head,show orientation (Fin.cons b (u i)) (P i) a a=_ from diag i a,sum,mul_pow]
    change (b+T i)*(P i a 0)^2=D*((P i a 0)^2*(V i 0)^2)
    fin_cases i
    · change (b+T 0)*(P 0 a 0)^2=D*((P 0 a 0)^2*s^2)
      rw [S];field_simp [dp.ne']
    · change (b+T 1)*(P 1 a 0)^2=D*((P 1 a 0)^2*t^2)
      rw [U];field_simp [dp.ne']
  · exact other 0 1 (by decide)
  · intro a;rw [head,head];exact mul_div_mul_left _ _ (pos 0 a).ne'
  · intro a;rw [head,head];exact mul_div_mul_left _ _ (pos 1 a).ne'

end
end VolumePaper.PairEnd

