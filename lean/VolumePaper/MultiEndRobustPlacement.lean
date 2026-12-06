import VolumePaper.MultiEndRobustGroupFloor
import VolumePaper.MultiEndPlaced
import VolumePaper.MultiEndDirectReserveGlobal

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Physical direct comparison for one group frame, allowing l extra
observations beyond its rank. All reserve modes are isolated real spectral
axes. All contrasts, singleton and repeated rows occur at actual physical
labels. -/
theorem robust_direct_placement {n k t p u l : ℕ} (ht : 0<t) (kn : k≤n)
    (kl : k≤p+t+l) (lt : l≤t) (w : Fin n→ℝ) (wp : ∀j,0<w j)
    (d : Fin (4*t)→ℕ) (f : NoiseAxes (4*t) d ⊕ (Fin p ⊕ Fin u) ≃ Fin n)
    (idx : Fin t ↪ Fin (4*t)) (U : RMat (4*t) t) (pu : Parseval U) {L η Z : ℝ}
    (lp : 0<L) (np : 0<η) (zp : 0≤Z) (frame : RobustFrameFloor U l Z)
    (prior : ∀j,L≤w (f (.inl (.inl (idx j))))) (reserve : ∀j,L≤w (f (.inr (.inl j))))
    (mass : ∀i,η≤∑a,w (f (.inl (.inr ⟨i,a⟩)))) :
    min L (η*Z/(1+η*Z/L))≤x w k := by
  classical
  let N := 4*t
  let phys := physicalLabels d f
  let spec (i : Fin N) (a : Fin (d i)) := w (f (.inl (.inr ⟨i,a⟩)))
  obtain ⟨O,P,ort,sig,off,within,cross,vari,res,left,right⟩ :=
    direct_orientation_layout d f spec (fun _ _ => wp _) idx U pu (1 : Square p) (by simp [Orthogonal,Parseval])
  let F : Fin p ↪ Fin n := Function.Embedding.inl.trans (Function.Embedding.inr.trans phys.toEmbedding)
  let H : Fin p ↪ Fin n := Function.Embedding.inl.trans (Function.Embedding.inr.trans f.toEmbedding)
  let axes : Fin t ⊕ (Σ i,Fin (d i)) ↪ Fin n :=
    (idx.sumMap (Function.Embedding.refl _)).trans (Function.Embedding.inl.trans f.toEmbedding)
  let head : Fin t ↪ Fin n := Function.Embedding.inl.trans axes
  let active := pileCoordinates d f
  have outside (j : Fin p) : F j∉active := by simp [active,pileCoordinates,F,phys]
  apply x_lower_of_orientation kn w wp O ort
  intro I hI
  obtain ⟨C,per⟩ := physical_row_errors w wp O ort I
  obtain ⟨_,_,sum⟩ := physical_explained_diagonal w wp O ort I
  simp only [per] at sum
  let err (j k : Fin n) := w k*((if j=k then 1 else 0)-∑x : I,C j x*O x k)^2
  change residual (orientation w O) I=(∑j,∑k,err j k) at sum
  rw [sum]
  have non (j k) : 0≤err j k := mul_nonneg (wp _).le (sq_nonneg _)
  by_cases miss : ∃j,F j∉I
  · obtain ⟨j,jx⟩ := miss
    have zero (x : I) : O x (H j)=0 := by
      obtain ⟨y,hy⟩ := phys.surjective x.val
      rw [←hy]
      rcases y with y|(r|q)
      · exact left y j
      · have ne : r≠j := by
          rintro rfl
          apply jx
          change phys (.inr (.inl r))∈I
          rw [hy]
          exact x.property
        exact (res r j).trans (by simp [Matrix.one_apply,ne])
      · exact right q j
    have one : err (H j) (H j)=w (H j) := by simp [err,zero]
    apply (min_le_left _ _).trans ((reserve j).trans _)
    exact one.symm.le.trans ((single_le_sum (s:=univ) (fun i _ => non (H j) i) (mem_univ _)).trans
      (single_le_sum (s:=univ) (fun i _ => sum_nonneg (fun z _ => non i z)) (mem_univ _)))
  · push Not at miss
    let A := univ.filter (fun x : I => x.val∈active)
    have card := reserve_active_card active I F outside hI miss
    have cnt : A.card≤t+l := by dsimp only [A]; omega
    let first : Fin (4*t) := ⟨0,by omega⟩
    let src (x : I) : Fin N := (phys.symm x.val).elim Sigma.fst (fun _ => first)
    let z (x : I) := (phys.symm x.val).elim (fun y => P y.1 y.2 0) (fun _ => 0)
    have sex (x : I) : x∈A ↔ (phys.symm x.val).isLeft := by simp [A,active,pileCoordinates,phys]
    have tags (x : I) (i : Fin N) (a : Fin (d i+1)) (eq : phys (.inl ⟨i,a⟩)=x.val) :
        src x=i ∧ z x=P i a 0 ∧ x∈A := by simp [src,z,sex,←eq]
    have low := observed_robust_group_floor w wp O I C d axes A src z U lp np zp lt cnt frame prior
    have entries (x : I) (j : Fin t) : O x (axes (.inl j))=(if x∈A then z x*U (src x) j else 0) := by
      obtain ⟨y,eq⟩ := phys.surjective x.val
      rcases y with ⟨i,a⟩|y
      · obtain ⟨h1,h2,h3⟩ := tags x i a eq
        rw [if_pos h3,h1,h2,←eq]
        exact sig i a j
      · have hn : x∉A := by simp [sex,←eq]
        rw [if_neg hn,←eq]
        exact off y (.inl (idx j))
    have support (x : I) (i : Fin N) (a : Fin (d i)) (nz : O x (axes (.inr ⟨i,a⟩))≠0) :
        x∈A ∧ src x=i := by
      obtain ⟨y,eq⟩ := phys.surjective x.val
      rcases y with ⟨s,b⟩|y
      · obtain ⟨tag,_,mem⟩ := tags x s b eq
        refine ⟨mem,tag.trans ?_⟩
        by_contra ne
        exact nz (eq ▸ cross s i ne b a)
      · exact (nz (eq ▸ off y (.inr ⟨i,a⟩))).elim
    have var (x : I) (hx : x∈A) :
        η*(z x)^2 ≤ ∑a,w (axes (.inr ⟨src x,a⟩))*(O x (axes (.inr ⟨src x,a⟩)))^2 := by
      obtain ⟨y,eq⟩ := phys.surjective x.val
      rcases y with ⟨i,b⟩|y
      · obtain ⟨tag,scale,_⟩ := tags x i b eq
        rw [tag,scale,←eq]
        change _≤∑a,spec i a*(O (phys (.inl ⟨i,b⟩)) (f (.inl (.inr ⟨i,a⟩))))^2
        have ent (a : Fin (d i)) : O (phys (.inl ⟨i,b⟩)) (f (.inl (.inr ⟨i,a⟩)))=P i b a.succ := within i b a
        simp only [ent]
        rw [(vari i b).2]
        exact mul_le_mul_of_nonneg_right (mass i) (sq_nonneg _)
      · simp [sex,←eq] at hx
    apply (low entries support var).trans
    have totals := sum_le_sum_of_subset_of_nonneg (f:=fun j => ∑k,err j k) (subset_univ (univ.map head))
      (fun j _ _ => sum_nonneg (fun k _ => non j k))
    rw [sum_map] at totals
    exact totals

#print axioms robust_direct_placement
end VolumePaper.MultiEnd
