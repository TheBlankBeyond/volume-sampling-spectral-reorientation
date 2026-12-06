import VolumePaper.FixedEndInverseActiveAxes
import VolumePaper.FixedEndActualPacks

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The mass of any contiguous initial segment of the tail is bounded by
the complete physical tail mass. -/
theorem inverse_segment_mass {n r q : ℕ} (v : Fin n → ℝ) (hv : ∀ j,0≤v j) (room : r+q≤n) :
    (∑ x : Fin q,v ⟨r+x.val,by have := x.isLt; omega⟩)≤massAfter v r := by
  let e : Fin q ↪ Fin n := ⟨fun x => ⟨r+x.val,by have := x.isLt; omega⟩,fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  let J := univ.map e
  have sub : J ⊆ univ.filter (fun i : Fin n => r≤ i.val) := by
    intro k hk; obtain ⟨x,_,rfl⟩ := mem_map.mp hk
    simp [e]
  have lo := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => hv x)
  simpa only [J,sum_map,e,massAfter] using lo

/-- Sorted active spectra supply all eigenaxis and mass hypotheses of the
bin assembly, with a coarse ceiling S/(N−h+1). -/
theorem inverse_active_sorted_axes {r h d n : ℕ} (rh : r≤h) (hh : 0<h) (size : n=h*(d+1))
    (v : Fin n → ℝ) (hv : ∀ j,0≤v j) (ord : Antitone v) (A S : ℝ) (hA : 0≤A)
    (mass : massAfter v r≤S) (small : ∀ j,r≤j.val → v j≤A) :
    let idx := Fin.castLEEmb rh
    let B := S/((d*h:ℕ)+1:ℝ)
    ∃ f : (Fin h ⊕ (Σ _i : Fin h,Fin d)) ≃ Fin n,
      (∀ k,(f (.inl (idx k))).val=k.val) ∧
      (∀ i,i∉matchedPositions idx → v (f (.inl i))≤B) ∧
      (∀ i j,v (f (.inr ⟨i,j⟩))≤A) ∧
      (∀ i,Antitone (fun j : Fin d => v (f (.inr ⟨i,j⟩)))) ∧
      (∀ i,(h:ℝ)*(∑ j : Fin d,v (f (.inr ⟨i,j⟩)))≤S+(h:ℝ)*A) := by
  let idx := Fin.castLEEmb rh
  obtain ⟨f,left,right⟩ := inverse_active_axes rh size
  have dim : n=h+d*h := by rw [size]; ring
  have room : r+d*h≤n := by omega
  let mid (j : Fin (d*h)) := v ⟨r+j.val,by have := j.isLt; omega⟩
  have sorted : Antitone mid := fun i j eq => ord (show r+i.val≤r+j.val by omega)
  have bound j : mid j≤A := small _ (Nat.le_add_right _ _)
  obtain ⟨sm,_,sl⟩ := inverse_cyclic_contrast_loads hh mid (fun i => hv _) sorted A hA bound
  have fit i j : v (f (.inr ⟨i,j⟩))=mid (finProdFinEquiv (j,i)) := congrArg v (Fin.ext (right i j))
  have mm : (∑ i,mid i)≤S := (inverse_segment_mass (r:=r) (q:=d*h) v hv room).trans mass
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro k
    simpa [idx,k.isLt] using left (idx k)
  · intro i hi
    have ge : r≤ i.val := le_of_not_gt (fun below => hi ((mem_initial_heads rh i).mpr below))
    have axis : (f (.inl i)).val=d*h+i.val := by rw [left,if_neg (by omega)]
    have rich : r+(d*h+1)≤n := by have := i.isLt; omega
    have bulk := (inverse_segment_mass (r:=r) (q:=d*h+1) v hv rich).trans mass
    have each (j : Fin (d*h+1)) : v (f (.inl i))≤v ⟨r+j.val,(Nat.add_lt_add_left j.isLt r).trans_le rich⟩ :=
      ord (by change r+j.val≤(f (.inl i)).val; rw [axis]; have := j.isLt; omega)
    have cmp := (sum_le_sum (s:=univ) (fun j _ => each j)).trans bulk
    apply (le_div_iff₀ (show 0<((d*h:ℕ):ℝ)+1 by positivity)).mpr
    simpa [mul_comm] using cmp
  · intro i j; rw [fit]; exact bound _
  · intro i x y xy
    change v (f (.inr ⟨i,y⟩))≤v (f (.inr ⟨i,x⟩))
    rw [fit,fit]; exact sm i xy
  · intro i; simp_rw [fit]; exact (sl i).trans (add_le_add_left mm _)

end
end VolumePaper.FixedEnd

