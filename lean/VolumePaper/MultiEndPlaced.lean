import VolumePaper.MultiEndLayout
import VolumePaper.MultiEndDirectBlocks

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Physical coordinates occupied by the active piles. -/
noncomputable def pileCoordinates {n N p u : ℕ} (d : Fin N → ℕ)
    (f : NoiseAxes N d ⊕ (Fin p ⊕ Fin u) ≃ Fin n) : Finset (Fin n) :=
  univ.filter (fun x => ((physicalLabels d f).symm x).isLeft)

/-- One physical orientation protects all the labelled active head blocks
and places the reserve in its prescribed independent coordinate space. -/
theorem placed_direct_blocks {n h t g p u l : ℕ} (d : Fin (h*g) → ℕ)
    (f : NoiseAxes (h*g) d ⊕ (Fin p ⊕ Fin u) ≃ Fin n)
    (idx : Fin (t*g) ↪ Fin (h*g)) (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (U : RMat h t) (hU : Parseval U) (Q : Square p) (hQ : Orthogonal Q)
    {L η : ℝ} (hL : 0<L) (hη : 0<η) (hgl : l<g) (hh : 0<h)
    (prior : ∀ j,L≤v (f (.inl (.inl (idx j)))))
    (mass : ∀ i,η ≤ ∑ a,v (f (.inl (.inr ⟨i,a⟩)))) :
    let phys := physicalLabels d f
    let F : Fin p ↪ Fin n := Function.Embedding.inl.trans (Function.Embedding.inr.trans phys.toEmbedding)
    let H : Fin p ↪ Fin n := Function.Embedding.inl.trans (Function.Embedding.inr.trans f.toEmbedding)
    ∃ O : Square n, Orthogonal O ∧ (∀ i j,O (F i) (H j)=Q i j) ∧
      (∀ x,x ∉ Set.range F → ∀ j,O x (H j)=0) ∧
      (∀ j,F j ∉ pileCoordinates d f) ∧
      ∀ (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ),
        ((univ : Finset I).filter (fun x => x.val ∈ pileCoordinates d f)).card ≤g*t+l →
        min L ((g-l:ℕ)*(η*basisCost U/(1+η*basisCost U/L))) ≤
          ∑ b : Fin g, ∑ j : Fin t, ∑ k,v k*
            ((if f (.inl (.inl (idx (finProdFinEquiv (j,b)))))=k then 1 else 0)-
              ∑ x : I,C (f (.inl (.inl (idx (finProdFinEquiv (j,b)))))) x*O x k)^2 := by
  classical
  let phys := physicalLabels d f
  let noise (i : Fin (h*g)) (a : Fin (d i)) := v (f (.inl (.inr ⟨i,a⟩)))
  obtain ⟨O,P,hO,sigs,off,within,cross,variance,res,left,right⟩ :=
    direct_orientation_layout d f noise (fun _ _ => hv _) idx (copies g U)
      (copies_parseval g U hU) Q hQ
  refine ⟨O,hO,res,?_,?_,?_⟩
  · intro x hx j
    obtain ⟨y,rfl⟩ := phys.surjective x
    rcases y with y | (i | i)
    · exact left y j
    · exact False.elim (hx ⟨i,rfl⟩)
    · exact right i j
  · intro j
    change phys (.inr (.inl j)) ∉ pileCoordinates d f
    simp [phys,pileCoordinates]
  intro I C count
  let E := @finProdFinEquiv h g
  let T := @finProdFinEquiv t g
  let d' (a : Fin h × Fin g) := d (E a)
  let ne : (Σ pair,Fin (d' pair)) ↪ (Σ i,Fin (d i)) :=
    ⟨fun a => ⟨E a.1,a.2⟩,by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      obtain rfl : i=j := E.injective (congrArg Sigma.fst eq)
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun (s : Σ j,Fin (d j)) => s.2.val) eq))⟩
  let axes := (((T.toEmbedding.trans idx).sumMap ne).trans
    (Function.Embedding.inl.trans f.toEmbedding))
  let first : Fin (h*g) := ⟨0,Nat.mul_pos hh (by omega)⟩
  let tag (x : Fin n) : Fin h × Fin g :=
    E.symm ((phys.symm x).elim Sigma.fst (fun _ => first))
  let z (x : Fin n) := (phys.symm x).elim (fun w => P w.1 w.2 0) (fun _ => 0)
  have mem (y : PileRows (h*g) d) : phys (.inl y) ∈ pileCoordinates d f := by
    simp [phys,pileCoordinates]
  have nmem (y : Fin p ⊕ Fin u) : phys (.inr y) ∉ pileCoordinates d f := by
    simp [phys,pileCoordinates]
  have tags (a : Fin h × Fin g) (i : Fin (d (E a)+1)) :
      tag (phys (.inl ⟨E a,i⟩))=a := by simp [tag]
  have zs (a : Fin (h*g)) (i : Fin (d a+1)) :
      z (phys (.inl ⟨a,i⟩))=P a i 0 := by simp [z]
  apply direct_blocks_error v hv O I C d' axes (pileCoordinates d f)
    (fun x => (tag x).2) (fun x => (tag x).1) z U hL hη hgl count (fun j => prior _)
  · intro x j b
    obtain ⟨y,rfl⟩ := phys.surjective x
    cases y with
    | inl y =>
      rcases y with ⟨a,i⟩
      obtain ⟨q,rfl⟩ := E.surjective a
      change O (phys (.inl ⟨E q,i⟩)) (f (.inl (.inl (idx (T (j,b))))))=_
      rw [sigs]
      simp only [mem,true_and,tags,zs]
      change P (E q) i 0 * (blockDiagonal (fun _ : Fin g => U)) (E.symm (E q))
        (T.symm (T (j,b))) = _
      simp only [Equiv.symm_apply_apply,blockDiagonal_apply]
      by_cases hit : q.2=b <;> simp [hit]
    | inr y =>
      change O (phys (.inr y)) (f (.inl (.inl (idx (T (j,b))))))=_
      rw [off,if_neg (fun h => nmem y h.1)]
  · intro q a x hx
    obtain ⟨y,rfl⟩ := phys.surjective x
    cases y with
    | inl y =>
      rcases y with ⟨s,i⟩
      have eq : s=E q := by
        by_contra no
        exact hx (cross s (E q) no i a)
      subst s
      exact ⟨mem _,by simp [tags]⟩
    | inr y => exact False.elim (hx (off _ _))
  · intro x hx
    obtain ⟨y,rfl⟩ := phys.surjective x
    cases y with
    | inr y => exact False.elim (nmem y hx)
    | inl y =>
      rcases y with ⟨s,i⟩
      obtain ⟨q,rfl⟩ := E.surjective s
      rw [zs]
      suffices any : ∀ (s : Fin h × Fin g), s=q → η * (P (E q) i 0)^2 ≤
          ∑ a,v (axes (.inr ⟨s,a⟩))*(O (phys (.inl ⟨E q,i⟩)) (axes (.inr ⟨s,a⟩)))^2 from
        any _ (tags _ _)
      intro s hs
      subst s
      change η * (P (E q) i 0)^2 ≤ ∑ a, noise (E q) a*
        (O (phys (.inl ⟨E q,i⟩)) (f (.inl (.inr ⟨E q,a⟩))))^2
      calc
        _ ≤ (∑ a,noise (E q) a)*(P (E q) i 0)^2 := mul_le_mul_of_nonneg_right (mass _) (sq_nonneg _)
        _ = ∑ a,noise (E q) a*(P (E q) i a.succ)^2 := (variance _ _).2.symm
        _ = _ := sum_congr rfl (fun a _ => congrArg (fun w : ℝ => noise (E q) a*w^2)
          (within (E q) i a).symm)

#print axioms placed_direct_blocks
end VolumePaper.MultiEnd
