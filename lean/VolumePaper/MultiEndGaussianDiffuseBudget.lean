import VolumePaper.MultiEndRidgePlacement
import VolumePaper.MultiEndPileLabels
import VolumePaper.MultiEndDiffusePiles

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- For every positive ordered spectrum with k−l strong heads at cap L,
the diffuse suffix itself supplies contrast piles. The returned comparison
is against the unrestricted physical maximin on this exact spectrum. -/
theorem gaussian_ridged_diffuse_direct {k t l p m h : ℕ} (ht : 4≤t) (kh : 0<h)
    (size : 3*Real.sqrt (2*t:ℕ)≤h) (rk : t+l≤k) (mm : 0<m)
    (w : Fin (k+(p+(3*t+m)))→ℝ) (wp : ∀j,0<w j) (hs : Antitone w)
    {L η A : ℝ} (lp : 0<L) (np : 0<η)
    (head : ∀j : Fin (k+(p+(3*t+m))),j.val<k-l → L≤w j)
    (atom : ∀j : Fin (3*t+m),w ((j.natAdd p).natAdd k)≤A)
    (mass : η≤((∑j : Fin (3*t+m),w ((j.natAdd p).natAdd k))-((3*t:ℕ)+(4*t:ℕ):ℝ)*A)/(4*t:ℕ)) :
    let b := (l:ℝ)+x w k/L
    b≤t → ((t:ℝ)/128*η)*(((t:ℝ)-b)/2-h-x w k*L⁻¹)≤(7/2:ℝ)*x w k*(b+h+x w k*L⁻¹) := by
  classical
  let a (j : Fin (p+(3*t+m))) := w (j.natAdd k)
  have ordered : Antitone a := fun i j h => hs (show i.natAdd k≤j.natAdd k by
    change k+i.val≤k+j.val
    exact Nat.add_le_add_left h k)
  obtain ⟨comp,nc,piles,apart,free,loads⟩ := diffuse_tail_placement (c:=3*t) (N:=4*t)
    (by omega) mm a (fun _ => (wp _).le) ordered A atom
  have tn : t≤4*t := by omega
  obtain ⟨u,f,top,res,within⟩ := tail_pile_labels (l:=l) tn rk comp (by omega) piles apart free
  let idx := Fin.castLEEmb tn
  obtain ⟨U,par,frame⟩ := gaussian_padded_ridge_frame ht kh size
  apply ridge_direct_placement (h:=h) (by omega) (Nat.le_add_right _ _)
    (by omega : k≤k-t-l+t+l) w wp _ f idx U par lp np frame
  · intro j
    apply head
    rw [show (f (.inl (.inl (idx j)))).val=j.val from top j]
    have := j.isLt
    omega
  · intro j
    apply head
    rw [res]
    have := j.isLt
    omega
  · intro i
    simp only [within]
    have eq := (piles i).equivFin.symm.sum_comp (fun j : piles i => a j.val)
    rw [Finset.sum_coe_sort] at eq
    exact (mass.trans (loads i)).trans_eq eq.symm

#print axioms gaussian_ridged_diffuse_direct
end VolumePaper.MultiEnd
