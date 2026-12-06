import VolumePaper.PairEndFiniteSevenPadding

namespace VolumePaper.PairEnd
open Finset
noncomputable section

private theorem pair_weighted_sum {ι : Type*} [Fintype ι]
    (a b c : ι → ι → ℝ) (p f : ι → ℝ)
    (rows : ∀i,(∑j,a i j)+(∑j,c i j)+(∑j,b j i)=p i)
    :
    (∑i,∑j,(a i j*f i+b i j*f j+c i j*f i))=∑i,p i*f i := by
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j=>b i j*f j)]
  simp only [←sum_mul]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←rows i]
  ring

/-- Barycentric reduction with a specified mean. Positive pair weights either
straddle zero strictly or are supported on a single zero. -/
theorem two_moment_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p d : ι→ℝ) (pp : ∀i,0≤p i) (total : ∑i,p i=1) (balance : ∑i,p i*d i=0) :
    ∃ w : ι×ι→ℝ, (∀ij,0≤w ij) ∧ (∑ij,w ij)=1 ∧
      (∀i j,0<w (i,j) → (d i<0 ∧ 0<d j) ∨ (i=j ∧ d i=0)) ∧
      ∀(F : ι→ℝ) (G : ι→ι→ℝ),
        (∀i j,d i<0 → 0<d j → G i j≤(d j*F i-d i*F j)/(d j-d i)) →
        (∀i,d i=0 → G i i≤F i) →
        (∑ij,w ij*G ij.1 ij.2)≤∑i,p i*F i := by
  classical
  let u i := max (-d i) 0
  let v i := max (d i) 0
  have uv i : v i-u i=d i := by dsimp [u,v]; rcases le_total 0 (d i) with h|h <;> simp [max_eq_left,max_eq_right,h,neg_nonpos.mpr,neg_nonneg.mpr]
  let D := ∑j,p j*v j
  have D0 : 0≤D := sum_nonneg (fun j _=>mul_nonneg (pp j) (le_max_right _ _))
  have bal : ∑j,p j*u j=D := by
    have eq (i) : p i*v i-p i*u i=p i*d i := by rw [←mul_sub,uv]
    have both : (∑i,p i*v i)-(∑i,p i*u i)=0 := by rw [←sum_sub_distrib];simpa only [eq] using balance
    dsimp only [D];linarith
  by_cases z : D=0
  · have uvz i : p i*v i=0 := (sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (pp j) (le_max_right _ _))).mp z i (mem_univ _)
    have uuz i : p i*u i=0 := (sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (pp j) (le_max_right _ _))).mp (bal.trans z) i (mem_univ _)
    have tie i (h : 0<p i) : d i=0 := by
      have u0 := (mul_eq_zero.mp (uuz i)).resolve_left h.ne'
      have v0 := (mul_eq_zero.mp (uvz i)).resolve_left h.ne'
      rw [←uv i,u0,v0,sub_self]
    refine ⟨fun ij=>if ij.1=ij.2 then p ij.1 else 0,?_,?_,?_,?_⟩
    · intro ij;dsimp only;split <;> first | exact pp _ | exact le_rfl
    · rw [Fintype.sum_prod_type];simpa using total
    · intro i j h
      change 0<(if i=j then p i else 0) at h
      split at h
      · next hj => exact Or.inr ⟨hj,tie _ h⟩
      · exact False.elim (lt_irrefl _ h)
    · intro F G pair same
      rw [Fintype.sum_prod_type]
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
      apply sum_le_sum
      intro i _
      by_cases h : p i=0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (same i (tie _ (lt_of_le_of_ne (pp i) (Ne.symm h)))) (pp i)
  have dp : 0<D := lt_of_le_of_ne D0 (Ne.symm z)
  let a i j := if d i<0 then (p i/D)*(p j*v j) else 0
  let b i j := if 0<d j then (p j/D)*(p i*u i) else 0
  let c i j := if i=j ∧ d i=0 then p i else 0
  have a0 i j : 0≤a i j := by dsimp only [a];split <;> first | exact mul_nonneg (div_nonneg (pp _) dp.le) (mul_nonneg (pp _) (le_max_right _ _)) | exact le_rfl
  have b0 i j : 0≤b i j := by dsimp only [b];split <;> first | exact mul_nonneg (div_nonneg (pp _) dp.le) (mul_nonneg (pp _) (le_max_right _ _)) | exact le_rfl
  have c0 i j : 0≤c i j := by dsimp only [c];split <;> first | exact pp _ | exact le_rfl
  have ac i : ∑j,a i j=if d i<0 then p i else 0 := by
    by_cases h : d i<0
    · simp only [a,if_pos h,←mul_sum]; change p i/D*D=p i;field_simp
    · simp [a,h]
  have bc i : ∑j,b j i=if 0<d i then p i else 0 := by
    by_cases h : 0<d i
    · simp only [b,if_pos h,←mul_sum,bal];field_simp
    · simp [b,h]
  have cc i : ∑j,c i j=if d i=0 then p i else 0 := by
    by_cases h : d i=0 <;> simp [c,h]
  have rows i : (∑j,a i j)+(∑j,c i j)+(∑j,b j i)=p i := by
    rw [ac,cc,bc];rcases lt_trichotomy (d i) 0 with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,ne_of_gt h,not_lt.mpr h.le]
  let w (ij : ι×ι) := a ij.1 ij.2+b ij.1 ij.2+c ij.1 ij.2
  have no (i j) (h : ¬(d i<0 ∧ 0<d j)) : a i j=0 ∧ b i j=0 := by
    by_cases hi : d i<0
    · have hj : d j≤0 := le_of_not_gt (fun k=>h ⟨hi,k⟩)
      simp [a,b,hi,not_lt.mpr hj,v,max_eq_right hj]
    · have u0 : u i=0 := max_eq_right (neg_nonpos.mpr (le_of_not_gt hi))
      simp [a,b,hi,u0]

  refine ⟨w,(fun ij=>add_nonneg (add_nonneg (a0 _ _) (b0 _ _)) (c0 _ _)),?_,?_,?_⟩
  · have h := pair_weighted_sum a b c p (fun _=>1) rows
    rw [Fintype.sum_prod_type]
    simpa only [w,mul_one,total] using h
  · intro i j h
    by_cases k : d i<0 ∧ 0<d j
    · exact Or.inl k
    · obtain ⟨ax,bx⟩ := no _ _ k
      change 0<a i j+b i j+c i j at h
      rw [ax,bx,zero_add,zero_add] at h
      by_contra! hh
      have nc : ¬(i=j ∧ d i=0) := fun kj=>hh.2 kj.1 kj.2
      simp [c,nc] at h
  · intro F G pair same
    rw [Fintype.sum_prod_type,←pair_weighted_sum a b c p F rows]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    change (a i j+b i j+c i j)*G i j≤_
    by_cases k : d i<0 ∧ 0<d j
    · have ui : u i= -d i := max_eq_left (neg_nonneg.mpr k.1.le)
      have vj : v j=d j := max_eq_left k.2.le
      have cg : c i j=0 := by simp [c,k.1.ne]
      rw [cg,add_zero,zero_mul,add_zero]
      have g := (le_div_iff₀ (sub_pos.mpr (k.1.trans k.2))).mp (pair i j k.1 k.2)
      have sc := mul_le_mul_of_nonneg_left g (mul_nonneg (div_nonneg (pp i) dp.le) (pp j))
      simp only [a,b,if_pos k.1,if_pos k.2,ui,vj]
      convert sc using 1 <;> ring
    · obtain ⟨ax,bx⟩ := no _ _ k
      rw [ax,bx,zero_add,zero_add,zero_mul,zero_mul,zero_add,zero_add]
      by_cases h : i=j ∧ d i=0
      · rcases h with ⟨rfl,h⟩
        exact mul_le_mul_of_nonneg_left (same _ h) (c0 _ _)
      · simp [c,h]

end
end VolumePaper.PairEnd
