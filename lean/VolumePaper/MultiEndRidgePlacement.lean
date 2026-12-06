import VolumePaper.MultiEndObservedRidge
import VolumePaper.MultiEndPartialReserve
import VolumePaper.MultiEndReserveDebit
import VolumePaper.MultiEndPlaced

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Physical ridge placement at an arbitrary positive prior cap. Reserve
misses, repeated rows and unseen directions are all charged against the
actual unrestricted physical budget. -/
theorem ridge_direct_placement {n k t p u l h : ℕ} (ht : 0<t) (kn : k≤n)
    (kl : k≤p+t+l) (w : Fin n→ℝ) (wp : ∀j,0<w j)
    (d : Fin (4*t)→ℕ) (f : NoiseAxes (4*t) d ⊕ (Fin p ⊕ Fin u) ≃ Fin n)
    (idx : Fin t ↪ Fin (4*t)) (U : RMat (4*t) t) (pu : Parseval U) {L η : ℝ}
    (lp : 0<L) (np : 0<η) (frame : PaddedRidgeFrame U h)
    (prior : ∀j,L≤w (f (.inl (.inl (idx j))))) (reserve : ∀j,L≤w (f (.inr (.inl j))))
    (mass : ∀i,η≤∑a,w (f (.inl (.inr ⟨i,a⟩)))) :
    let b := (l:ℝ)+x w k/L
    b≤t → ((t:ℝ)/128*η)*(((t:ℝ)-b)/2-h-x w k*L⁻¹)≤(7/2:ℝ)*x w k*(b+h+x w k*L⁻¹) := by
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
  let b := (l:ℝ)+x w k/L
  change b≤t → _
  intro room
  obtain ⟨I,hI,smin⟩ := physical_selection_at_budget kn w wp O ort
  obtain ⟨C,per⟩ := physical_row_errors w wp O ort I
  obtain ⟨_,_,sum⟩ := physical_explained_diagonal w wp O ort I
  simp only [per] at sum
  let err (j k : Fin n) := w k*((if j=k then 1 else 0)-∑x : I,C j x*O x k)^2
  change residual (orientation w O) I=(∑j,∑k,err j k) at sum
  have budget : (∑j,∑k,err j k)≤x w k := sum.symm.le.trans smin
  have non (j k) : 0≤err j k := mul_nonneg (wp _).le (sq_nonneg _)
  have hn : 0≤x w k := (sum_nonneg (fun j _ => sum_nonneg (fun k _ => non j k))).trans budget
  have bn : 0≤b := add_nonneg (Nat.cast_nonneg _) (div_nonneg hn lp.le)
  have absent (j : Fin p) (jx : F j∉I) (x : I) : O x (H j)=0 := by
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
  let Miss := univ.filter (fun j : Fin p => F j∉I)
  have paid := (isolated_reserve_count_cost I O C w wp F H reserve absent).trans budget
  change L*(Miss.card:ℝ)≤x w k at paid
  rw [mul_comm,←le_div_iff₀ lp] at paid
  let A := univ.filter (fun x : I => x.val∈active)
  have count := partial_reserve_active_card active I F outside hI
  change A.card+p≤k+Miss.card at count
  have aux : A.card≤t+l+Miss.card := by omega
  have cc : (A.card:ℝ)≤(t:ℝ)+l+Miss.card := by exact_mod_cast aux
  have cnt : (A.card:ℝ)≤(t:ℝ)+b := by dsimp only [b]; linarith only [cc,paid]
  let first : Fin (4*t) := ⟨0,by omega⟩
  let src (x : I) : Fin N := (phys.symm x.val).elim Sigma.fst (fun _ => first)
  let z (x : I) := (phys.symm x.val).elim (fun y => P y.1 y.2 0) (fun _ => 0)
  have sex (x : I) : x∈A ↔ (phys.symm x.val).isLeft := by simp [A,active,pileCoordinates,phys]
  have tags (x : I) (i : Fin N) (a : Fin (d i+1)) (eq : phys (.inl ⟨i,a⟩)=x.val) :
      src x=i ∧ z x=P i a 0 ∧ x∈A := by simp [src,z,sex,←eq]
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
  have totals := sum_le_sum_of_subset_of_nonneg (f:=fun j => ∑k,err j k) (subset_univ (univ.map head))
    (fun j _ _ => sum_nonneg (fun k _ => non j k))
  rw [sum_map] at totals
  exact observed_ridge_group_budget w wp O I C d axes A src z U lp np hn bn room cnt frame prior
    entries support var (totals.trans budget)

#print axioms ridge_direct_placement
end VolumePaper.MultiEnd

