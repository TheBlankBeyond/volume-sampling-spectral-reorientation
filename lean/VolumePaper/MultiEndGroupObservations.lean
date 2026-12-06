import VolumePaper.MultiEndGaussianNestedIndex

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Split the actual active rows into singly visited and multiply visited
groups. The latter consume at least one extra observation each. -/
theorem split_group_observations {α : Type*} [Fintype α] (A : Finset α) {N : ℕ}
    (src : α → Fin N) :
    ∃E D : Finset (Fin N),Disjoint E D ∧ E∪D=A.image src ∧
      2*E.card+D.card≤A.card ∧
      ∃obs : Fin D.card ↪ α,(∀i,obs i∈A ∧ src (obs i)=(D.equivFin.symm i).val) ∧
        (∀i,∀x∈A,src x=(D.equivFin.symm i).val → x=obs i) ∧
        (∀x∈A,x∉Set.range obs → src x∈E) := by
  classical
  let c (i : Fin N) := (A.filter (fun x => src x=i)).card
  let E := univ.filter (fun i => 2≤c i)
  let D := univ.filter (fun i => c i=1)
  have dis : Disjoint E D := by
    apply disjoint_left.mpr
    intro i he hd
    have e := (mem_filter.mp he).2
    have d := (mem_filter.mp hd).2
    change 2≤c i at e
    change c i=1 at d
    omega
  have pos (i) : 0<c i ↔ i∈A.image src := by
    simp only [c,card_pos,Finset.Nonempty,mem_filter,mem_image]
  have covers : E∪D=A.image src := by
    ext i
    rw [←pos]
    simp only [E,D,mem_union,mem_filter,mem_univ,true_and]
    omega
  have val (i : Fin N) : (if 2≤c i then 2 else 0)+(if c i=1 then 1 else 0)≤c i := by
    split_ifs <;> omega
  have nE : (∑i : Fin N,if 2≤c i then 2 else 0)=E.card*2 := by
    rw [←sum_filter]
    simp [E]
  have nD : (∑i : Fin N,if c i=1 then 1 else 0)=D.card := by rw [←sum_filter]; simp [D]
  have total : (∑i,c i)=A.card := (card_eq_sum_card_fiberwise (f:=src) (s:=A) (t:=univ)
    (fun _ _ => mem_univ _)).symm
  have low := sum_le_sum (s:=univ) (fun i _ => val i)
  rw [sum_add_distrib,nE,nD,total,Nat.mul_comm] at low
  have single (i : Fin D.card) : ∃x : α,A.filter (fun y => src y=(D.equivFin.symm i).val)={x} := by
    apply card_eq_one.mp
    exact (mem_filter.mp (D.equivFin.symm i).property).2
  choose row eq using single
  have eqv (i : Fin D.card) (x : α) : x∈A ∧ src x=(D.equivFin.symm i).val ↔ x=row i := by
    have hf : x∈A.filter (fun y => src y=(D.equivFin.symm i).val) ↔ x∈A ∧ src x=(D.equivFin.symm i).val := mem_filter
    simpa only [eq,mem_singleton] using hf.symm
  have key i := (eqv i _).mpr rfl
  have inj : Function.Injective row := by
    intro i j he
    apply D.equivFin.symm.injective
    apply Subtype.ext
    rw [←(key i).2,←(key j).2,he]
  let obs : Fin D.card ↪ α := ⟨row,inj⟩
  refine ⟨E,D,dis,covers,low,obs,key,fun i x hx hs => (eqv i x).mp ⟨hx,hs⟩,?_⟩
  intro x hx no
  have hit : src x∈E∪D := covers ▸ mem_image_of_mem src hx
  rcases mem_union.mp hit with he|hd
  · exact he
  · let j := D.equivFin ⟨src x,hd⟩
    have tag : src x=(D.equivFin.symm j).val := by simp [j]
    exact (no ⟨j,((eqv j x).mp ⟨hx,tag⟩).symm⟩).elim

#print axioms split_group_observations
end VolumePaper.MultiEnd
