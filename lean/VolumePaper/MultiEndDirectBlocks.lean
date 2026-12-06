import VolumePaper.MultiEndObserved
import VolumePaper.MultiEndBlocks

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Aggregate the actual errors of all active head axes. Rows from inactive
parts can be present in the chosen physical set. Pile repeats, deficient
blocks, excess rows and arbitrary estimator coefficients are all included. -/
theorem direct_blocks_error {n h t g l : ℕ} (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (d : Fin h × Fin g → ℕ)
    (axes : (Fin t × Fin g) ⊕ (Σ p,Fin (d p)) ↪ Fin n)
    (active : Finset (Fin n)) (block : Fin n → Fin g) (row : Fin n → Fin h)
    (z : Fin n → ℝ) (U : RMat h t) {L η : ℝ} (hL : 0<L) (hη : 0<η)
    (hgl : l<g)
    (count : ((univ : Finset I).filter (fun x => x.val ∈ active)).card ≤ g*t+l)
    (prior : ∀ j,L≤v (axes (.inl j)))
    (sig : ∀ (x : Fin n) j b, O x (axes (.inl (j,b))) =
      if x ∈ active ∧ block x=b then z x*U (row x) j else 0)
    (support : ∀ p a x,O x (axes (.inr ⟨p,a⟩))≠0 → x ∈ active ∧ (row x,block x)=p)
    (var : ∀ x ∈ active,η*(z x)^2 ≤ ∑ a,v (axes (.inr ⟨(row x,block x),a⟩))*
      (O x (axes (.inr ⟨(row x,block x),a⟩)))^2) :
    min L ((g-l:ℕ)*(η*basisCost U/(1+η*basisCost U/L))) ≤
      ∑ b : Fin g, ∑ j : Fin t, ∑ k,v k*((if axes (.inl (j,b))=k then 1 else 0)-
      ∑ x : I,C (axes (.inl (j,b))) x*O x k)^2 := by
  classical
  let A := (univ : Finset I).filter (fun x => x.val ∈ active)
  let F (b : Fin g) := A.filter (fun x => block x.val=b)
  let c (b : Fin g) := (F b).card
  let val := η*basisCost U/(1+η*basisCost U/L)
  let cost (b : Fin g) := ∑ j : Fin t, ∑ k,v k*((if axes (.inl (j,b))=k then 1 else 0)-
      ∑ x : I,C (axes (.inl (j,b))) x*O x k)^2
  have nonneg b : 0≤cost b := sum_nonneg (fun j _ =>
    sum_nonneg (fun k _ => mul_nonneg (hv k).le (sq_nonneg _)))
  have card : (∑ b,c b)=A.card := (card_eq_sum_card_fiberwise
    (f:=fun x : I => block x.val) (s:=A) (t:=univ) (fun _ _ => mem_univ _)).symm
  have casesBlock (b : Fin g) : (c b<t → L≤cost b) ∧ (c b=t → min L val≤cost b) := by
    let en := (F b).equivFin.symm
    let obs : Fin (c b) ↪ I := en.toEmbedding.trans (Function.Embedding.subtype (fun x => x ∈ F b))
    let src (i : Fin (c b)) := row (obs i)
    let embH : Fin t ↪ (Fin t × Fin g) := ⟨fun j => (j,b),fun _ _ h => congrArg Prod.fst h⟩
    let embN : Fin h ↪ (Fin h × Fin g) := ⟨fun i => (i,b),fun _ _ h => congrArg Prod.fst h⟩
    let no : (Σ i : Fin h,Fin (d (i,b))) ↪ (Σ p,Fin (d p)) :=
      ⟨fun y => ⟨(y.1,b),y.2⟩,by
        rintro ⟨i,a⟩ ⟨j,c⟩ h
        obtain rfl : i=j := congrArg (fun (v : Σ p,Fin (d p)) => v.1.1) h
        exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun (v : Σ p,Fin (d p)) => v.2.val) h))⟩
    let label := (embH.sumMap no).trans axes
    have mem (i : Fin (c b)) : (obs i).val ∈ active ∧ block (obs i).val=b := by
      have all := mem_filter.mp (en i).property
      exact ⟨(mem_filter.mp all.1).2,all.2⟩
    have get (x : I) (hx : x.val ∈ active) (hb : block x.val=b) : ∃ i,obs i=x := by
      have hx' : x ∈ F b := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hb⟩
      let a : F b := ⟨x,hx'⟩
      exact ⟨en.symm a,congrArg Subtype.val (en.apply_symm_apply a)⟩
    apply observed_direct_block v hv O I C (fun i => d (i,b)) label obs src
      (fun i => z (obs i)) U hL hη (fun j => prior (j,b))
    · intro i j
      exact (sig _ j b).trans (if_pos (mem i))
    · intro x outside j
      have miss : ¬(x.val ∈ active ∧ block x.val=b) := fun hit =>
        outside (get x hit.1 hit.2)
      exact (sig _ j b).trans (if_neg miss)
    · intro j a x hx
      obtain ⟨hit,pair⟩ := support (j,b) a x.val hx
      obtain ⟨i,eq⟩ := get x hit (congrArg Prod.snd pair)
      refine ⟨i,eq,?_⟩
      exact (congrArg (fun s : I => row s.val) eq).trans (congrArg Prod.fst pair)
    · intro i
      have eq := (mem i).2
      have vv := var (obs i).val (mem i).1
      change η*z (obs i).val^2 ≤ ∑ a,v (axes (.inr ⟨(row (obs i),b),a⟩))*
        (O (obs i) (axes (.inr ⟨(row (obs i),b),a⟩)))^2
      rwa [eq] at vv
  change min L ((g-l:ℕ)*val) ≤ ∑ b,cost b
  by_cases all : ∀ b,t≤c b
  · let J := univ.filter (fun b => c b=t)
    have budget : g-l ≤ J.card := square_blocks_of_excess c all (card ▸ count)
    have h := sum_le_sum (s:=J) (fun b hb => (casesBlock b).2 (mem_filter.mp hb).2)
    simp only [sum_const,nsmul_eq_mul] at h
    have hb : 0≤basisCost U := VolumePaper.Ridge.basisCost_nonneg U
    have vp : 0≤val := by dsimp [val]; positivity
    have cB : ((g-l:ℕ):ℝ)≤J.card := by exact_mod_cast budget
    have cpos : (1:ℝ)≤(g-l:ℕ) := by exact_mod_cast (by omega : 1≤g-l)
    have one : min L ((g-l:ℕ)*val) ≤ (g-l:ℕ)*min L val := by
      rcases le_total L val with lo | lo
      · rw [min_eq_left lo]
        exact (min_le_left _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_right cpos hL.le])
      · rw [min_eq_right lo]
        exact min_le_right _ _
    exact one.trans ((mul_le_mul_of_nonneg_right cB (le_min hL.le vp)).trans
      (h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun b _ _ => nonneg b))))
  · push Not at all
    obtain ⟨b,hb⟩ := all
    exact (min_le_left _ _).trans (((casesBlock b).1 hb).trans
      (single_le_sum (s:=univ) (fun b _ => nonneg b) (mem_univ b)))

#print axioms direct_blocks_error
end VolumePaper.MultiEnd
