import VolumePaper.FixedEndInverseActiveEntries

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Cyclically deal a sorted list of h d nonnegative spectral weights
to h bins of d contrasts. Their loads differ by at most the largest weight,
and each load is at most the average plus that ceiling. -/
theorem inverse_cyclic_contrast_loads {h d : ℕ} (hh : 0<h)
    (v : Fin (d*h) → ℝ) (hv : ∀ x,0≤v x) (ordered : Antitone v)
    (A : ℝ) (hA : 0≤A) (cap : ∀ x,v x≤A) :
    let w (i : Fin h) (j : Fin d) := v (finProdFinEquiv (j,i))
    (∀ i,Antitone (w i)) ∧ (∀ i j,(∑ x,w i x)≤(∑ x,w j x)+A) ∧
      (∀ i,(h:ℝ)*(∑ x,w i x)≤(∑ j,v j)+(h:ℝ)*A) := by
  let w (i : Fin h) (j : Fin d) := v (finProdFinEquiv (j,i))
  have mono (i : Fin h) : Antitone (w i) := by
    intro x y xy
    apply ordered
    change i.val+h*x.val≤ i.val+h*y.val
    exact Nat.add_le_add_left (Nat.mul_le_mul_left h xy) _
  have loads (i j : Fin h) : (∑ x,w i x)≤(∑ x,w j x)+A := by
    cases d with
    | zero => simpa using hA
    | succ d =>
      have shift (x : Fin d) : w i x.succ≤w j x.castSucc := by
        apply ordered
        change j.val+h*x.val≤ i.val+h*(x.val+1)
        rw [Nat.mul_succ]
        omega
      rw [Fin.sum_univ_succ (w i),Fin.sum_univ_castSucc (w j)]
      have h0 := cap (finProdFinEquiv ((0 : Fin (d+1)),i))
      have he := hv (finProdFinEquiv (Fin.last d,j))
      change w i 0≤A at h0
      change 0≤w j (Fin.last d) at he
      linarith only [h0,he,sum_le_sum (s:=univ) (fun x _ => shift x)]
  have mass : (∑ j,∑ x,w j x)=∑ x,v x := by
    rw [sum_comm]
    simpa only [Fintype.sum_prod_type,w] using Equiv.sum_comp finProdFinEquiv v
  refine ⟨mono,loads,fun i => ?_⟩
  have S := sum_le_sum (s:=univ) (fun j _ => loads i j)
  simpa [sum_add_distrib,mass] using S

end
end VolumePaper.FixedEnd

