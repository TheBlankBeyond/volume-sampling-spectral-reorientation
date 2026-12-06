import VolumePaper.PairEndPairCost
import VolumePaper.PairEndPlanarCollapse
import VolumePaper.DesignBasis
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design ProjectorLimit
open scoped BigOperators Classical
noncomputable section

private theorem physical_three_core (x : Fin 3→ℝ) (xp : ∀i,0<x i) (xm : ∑i,x i=1) :
    ∃ U : RMat 3 2,Parseval U ∧ U*Uᵀ=1-vecMulVec (fun i => Real.sqrt (x i)) (fun i => Real.sqrt (x i)) := by
  let v (i : Fin 3) : ℝ := Real.sqrt (x i)
  let U₀ : RMat 3 1 := fun i _ => v i
  have hv : Parseval U₀ := by
    ext i j
    have ie : i=0 := Subsingleton.elim _ _
    have je : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    simp only [Parseval,Matrix.mul_apply,Matrix.transpose_apply,U₀,Matrix.one_apply,if_pos rfl]
    simpa only [v,←pow_two,Real.sq_sqrt (le_of_lt (xp _))] using xm
  let e : Fin 1 ↪ Fin 3 := Fin.natAddEmb 2
  obtain ⟨O,ho,c⟩ := extend_parseval e U₀ hv
  let U : RMat 3 2 := O.submatrix id (Fin.castAdd 1)
  have hl (i : Fin 3) : O i 2=v i := by
    simpa only [U₀] using c i 0
  refine ⟨U,?_,?_⟩
  · ext i j
    have eq := congrFun (congrFun ho (i.castAdd 1)) (j.castAdd 1)
    change (Oᵀ*O) (i.castAdd 1) (j.castAdd 1)=(1:Square 3) (i.castAdd 1) (j.castAdd 1) at eq
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,U,submatrix_apply,id_eq,Matrix.one_apply,
      Fin.castAdd_inj] using eq
  · ext i j
    have right : O*Oᵀ=1 := mul_eq_one_comm.mp (show Oᵀ*O=1 from ho)
    have eq := congrFun (congrFun right i) j
    change (O*Oᵀ) i j=(1:Square 3) i j at eq
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,hl] at eq
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,U,submatrix_apply,id_eq,
      Matrix.sub_apply,Matrix.vecMulVec_apply]
    change O i 0*O j 0+O i 1*O j 1=(1:Square 3) i j-v i*v j
    linarith only [eq]

theorem replicated_root_frame_lower {n : ℕ} (hn : 3≤n)
    (N : Fin 3→ℕ) (Np : ∀i,0<N i) (N1 : ∑i,N i=n)
    (E : (Σ i,Fin (N i))≃Fin n) (b : ℝ) (bp : 1<b)
    (root : ∑i,((N i:ℝ)/(n:ℝ))/(b-1+2*((N i:ℝ)/(n:ℝ)))=1) :
    (n:ℝ)*b≤B n 2 := by
  let p := fun i => (N i:ℝ)/(n:ℝ)
  let r := fun i => (b-1+2*p i)⁻¹
  let T := ∑i,r i
  let x := fun i => r i/T
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have pp i : 0<p i := div_pos (Nat.cast_pos.mpr (Np i)) np
  have den i : 0<b-1+2*p i := by linarith only [bp,pp i]
  have rp i : 0<r i := inv_pos.mpr (den i)
  have tp : 0<T := sum_pos (fun i _ => rp i) univ_nonempty
  have xp i : 0<x i := div_pos (rp i) tp
  have x1 : ∑i,x i=1 := by simp only [x,←sum_div]; exact div_self tp.ne'
  have p1 : ∑i,p i=1 := by simp only [p,←sum_div,←Nat.cast_sum,N1]; exact div_self np.ne'
  have xcost (i) : coreCost p x i=b := by
    have W : (∑j,p j*x j)=1/T := by
      simp only [x,←mul_div_assoc,←sum_div]
      rw [show (∑ j,p j*r j)=1 by simpa only [r,div_eq_mul_inv] using root]
    unfold coreCost
    rw [W]
    have D : (1/T)/x i=b-1+2*p i := by
      dsimp [x,r]
      field_simp [(den i).ne',tp.ne']
    rw [D]
    ring
  obtain ⟨V,Vp,VC⟩ := physical_three_core x xp x1
  let U := repeatedRows V N E
  have UP : Parseval U := repeated_rows_parseval V Vp N Np E
  have basis : hasBasis U := parseval_hasBasis U UP
  obtain ⟨J,Jc,Jdet,score⟩ := exists_min_basis U basis
  obtain ⟨i,j,ij,Jij⟩ := Finset.card_eq_two.mp Jc
  rw [Jij] at Jdet score
  obtain ⟨⟨g,u⟩,rfl⟩ := E.surjective i
  obtain ⟨⟨h,v⟩,rfl⟩ := E.surjective j
  have ne : g≠h := by
    intro e
    subst h
    have rr (s : Fin 2) : U (E ⟨g,u⟩) s=U (E ⟨g,v⟩) s := by simp [U,repeatedRows]
    let P := gram U {E ⟨g,u⟩,E ⟨g,v⟩}
    have singular : P.det=0 := by
      let i : ({E ⟨g,u⟩,E ⟨g,v⟩} : Finset (Fin n)) := ⟨E ⟨g,u⟩,by simp⟩
      let j : ({E ⟨g,u⟩,E ⟨g,v⟩} : Finset (Fin n)) := ⟨E ⟨g,v⟩,by simp⟩
      have ne : i≠j := fun h => ij (congrArg Subtype.val h)
      apply Matrix.det_zero_of_row_eq ne
      funext j
      simp only [P,gram,rows,Matrix.mul_apply,Matrix.transpose_apply]
      apply sum_congr rfl
      intro s _
      exact congrArg (· * U j s) (rr s)
    exact Jdet singular
  have exists_l : ∃ l : Fin 3,g≠l ∧ h≠l := by
    exact (show ∀ a b : Fin 3, ∃c : Fin 3,a≠c ∧ b≠c by decide) g h
  obtain ⟨l,gl,hl⟩ := exists_l
  have en : (principal (U*Uᵀ) {E ⟨g,u⟩,E ⟨h,v⟩})⁻¹.trace =
      ((1-x g)*(N h:ℝ)+(1-x h)*(N g:ℝ))/x l := by
    have formula := replicated_pair_trace V N Np E (fun _ => 1) 0 g h u v ij
    simp only [zero_smul,zero_add,Matrix.diagonal_one,Matrix.mul_one,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] at formula
    rw [VC] at formula
    have diag (i) : ((1:Square 3)-vecMulVec (fun j => Real.sqrt (x j)) (fun j => Real.sqrt (x j))) i i=1-x i := by
      simp [Matrix.vecMulVec_apply,Real.mul_self_sqrt (xp i).le]
    have off (i j : Fin 3) (ne : i≠j) :
      ((1:Square 3)-vecMulVec (fun j => Real.sqrt (x j)) (fun j => Real.sqrt (x j))) i j =
        -(Real.sqrt (x i)*Real.sqrt (x j)) := by simp [Matrix.one_apply,Matrix.vecMulVec_apply,ne]
    rw [diag,diag,off g h ne,off h g ne.symm] at formula
    have xall : x g+x h+x l=1 := (sum_of_three_distinct g h l ne gl hl x).symm.trans x1
    have ss (j) : Real.sqrt (x j)^2=x j := Real.sq_sqrt (xp j).le
    have det : (1-x g)*(1-x h)-(-(Real.sqrt (x g)*Real.sqrt (x h)))*(-(Real.sqrt (x h)*Real.sqrt (x g)))=x l := by
      nlinarith only [congrArg (fun v => v*(Real.sqrt (x h)^2)) (ss g),
        congrArg ((x g)*·) (ss h),xall]
    rw [det] at formula
    simpa only [mul_zero,zero_mul,zero_add] using formula
  have calcScore : ((1-x g)*(N h:ℝ)+(1-x h)*(N g:ℝ))/x l=(n:ℝ)*coreCost p x l := by
    have allP : p g+p h+p l=1 := (sum_of_three_distinct g h l ne gl hl p).symm.trans p1
    have allPX : (∑i,p i*x i)=p g*x g+p h*x h+p l*x l :=
      sum_of_three_distinct g h l ne gl hl (fun i => p i*x i)
    rw [coreCost,allPX,show (N g:ℝ)=(n:ℝ)*p g by dsimp [p]; field_simp [np.ne'],
      show (N h:ℝ)=(n:ℝ)*p h by dsimp [p]; field_simp [np.ne']]
    field_simp [(xp l).ne']
    have allX := (sum_of_three_distinct g h l ne gl hl x).symm.trans x1
    nlinarith only [congrArg (fun a => x l*a) allP,congrArg (fun a => p g*a) allX,
      congrArg (fun a => p h*a) allX]
  have H : (n:ℝ)*b=basisCost U := by
    rw [score]
    change (n:ℝ)*b=(principal (U*Uᵀ) {E ⟨g,u⟩,E ⟨h,v⟩})⁻¹.trace
    rw [en,calcScore,xcost]
  rw [H]
  exact le_csSup (basisCost_bddAbove n 2) ⟨U,UP,rfl⟩

#print axioms replicated_root_frame_lower
end
end VolumePaper.PairEnd
