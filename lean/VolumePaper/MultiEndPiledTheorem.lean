import VolumePaper.MultiEndDirectTheorem
import VolumePaper.MultiEndPileLabels

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Proposition 8.2 on the chosen tail subsets. The first isolated tails
and every other unused rank are filled into the remaining singleton axes.
An arbitrary choice of disjoint piles satisfies the result when their
smallest mass is at least η, so this also covers the prescribed cyclic one. -/
theorem direct_comparison_piles {k m h t g l : ℕ} (hgl : l<g) (ht : 0<t)
    (hth : t≤h) (rk : t*g+l≤k) (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i)
    (hs : Antitone v) (comp : Finset (Fin m)) (nc : comp.card=h*g-t*g)
    (pile : Fin (h*g) → Finset (Fin m))
    (apart : ∀i j,i≠j → Disjoint (pile i) (pile j)) (free : ∀i,Disjoint comp (pile i))
    {η : ℝ} (hη : 0<η) (mass : ∀i,η≤∑ a ∈ pile i,v (a.natAdd k))
    (U : RMat h t) (hU : Parseval U) :
    let r := t*g
    let L := v ⟨r-1,by have := Nat.mul_pos ht (by omega : 0<g); dsimp only [r]; omega⟩
    let V := ∑j : Fin (k-r-l),(v ⟨r+j.val,by have := j.isLt; omega⟩)⁻¹
    let score := min L ((g-l:ℕ)*(η*basisCost U/(1+η*basisCost U/L)))
    (∑j : Fin m,if k≤j.val then v (j.natAdd k) else 0) +
      (if k-r-l=0 then score else min ((k-r-l:ℕ)/V) score) ≤ x v k := by
  classical
  obtain ⟨u,f,top,res,within⟩ := tail_pile_labels (Nat.mul_le_mul_right g hth) rk comp nc pile apart free
  apply direct_comparison hgl ht hth rk v hv hs _ f top res hη _ U hU
  intro i
  simp only [within]
  have eq := (pile i).equivFin.symm.sum_comp (fun a : pile i => v (a.val.natAdd k))
  rw [eq,Finset.sum_coe_sort (pile i) (fun a => v (a.natAdd k))]
  exact mass i

#print axioms direct_comparison_piles
end VolumePaper.MultiEnd
