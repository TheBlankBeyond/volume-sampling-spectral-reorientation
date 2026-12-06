import VolumePaper.MultiEndGaussianSharpRepeated
import VolumePaper.MultiEndPopulation
import VolumePaper.MultiEndActiveBudget
import VolumePaper.MultiEndCompressed

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Actual prefix orientation: replicate the Gaussian rows with balanced
integer populations. A low physical x-budget imposes the quantitative
supporting-line constraint at this tail height, including the cost of
all repeated omitted labels. -/
theorem sharp_inverse_prefix_placement {n k r u t l h : ℕ} (ht : 1600≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) (kl : k≤n) (dim : n=t+r+(0+u)) (lt : l≤t)
    (room : (t-l)+u≤n-k) (pop : 4*t≤t+r)
    (f : Fin (t+r) ⊕ Fin (0+u) ≃ Fin n) (v : Fin n → ℝ) (vp : ∀j,0<v j)
    {w c : ℝ} (wp : 0<w) (cp : 0<c)
    (tail : ∀j : Fin t,(v (f (.inl (j.castAdd r))))⁻¹≤w)
    (head : ∀j : Fin r,(v (f (.inl (j.natAdd t))))⁻¹≤c) :
    let a : ℝ := ((t+r)/(4*t):ℕ)
    let D : ℝ := c*((t+r+4*t-1)/(4*t):ℕ)
    let B := x v k/a
    (((9/10:ℝ)*t)/w)*(((t-l:ℕ):ℝ)-h-2*B*D) ≤
      (7/2:ℝ)*B*((t:ℝ)-(t-l:ℕ)+h+2*B*D) := by
  classical
  let a : ℝ := ((t+r)/(4*t):ℕ)
  let D : ℝ := c*((t+r+4*t-1)/(4*t):ℕ)
  have np : 0<4*t := by omega
  have ap : 0<a := by dsimp only [a]; exact_mod_cast Nat.div_pos pop np
  have ceil : 0<(t+r+4*t-1)/(4*t) := Nat.div_pos (by omega) np
  have dp : 0<D := mul_pos cp (by exact_mod_cast ceil)
  obtain ⟨U,pu,score⟩ := sharp_repeated_row_ridge ht hp size
  obtain ⟨q,⟨e⟩,qp,pops⟩ := balanced_populations np pop
  let tag (j : Fin (t+r)) := (e.symm j).1
  let V : RMat (t+r) t := fun j i => U (tag j) i/Real.sqrt (q (tag j))
  have parse : Parseval V := population_lift q qp e U pu
  let active (j : Fin (t+r)) := v (f (.inl j))
  obtain ⟨O,ho,_,pay⟩ := inverse_scaled_selection active (fun _ => vp _) V parse wp.le cp.le tail head
  obtain ⟨J,jc,budget⟩ := active_minor_at_game_budget (a:=t-l) dim kl (by omega) room f v vp O ho
  let src (j : J) := tag j.val
  let z (i : J) := Real.sqrt (q (src i))
  have pp (i : J) : 0<z i := Real.sqrt_pos.mpr (by exact_mod_cast qp (src i))
  have sq (i : J) : (z i)^2=q (src i) := Real.sq_sqrt (Nat.cast_nonneg _)
  have test := pay J z a D ap.le dp pp
    (fun i => by rw [sq]; dsimp only [a]; exact_mod_cast (pops (src i)).1)
    (fun i => by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (pops (src i)).2) cp.le)
  let R := U.submatrix src id
  have actual : diagonal z*rows V J=R := by
    ext i j
    rw [Matrix.diagonal_mul]
    change z i*(U (src i) j/z i)=U (src i) j
    field_simp [(pp i).ne']
  dsimp only at test
  rw [actual] at test
  have rb : (D • (1 : Matrix J J ℝ)+w • (R*Rᵀ))⁻¹.trace≤x v k/a := by
    apply (le_div_iff₀ ap).mpr
    rw [mul_comm]
    exact test.trans budget
  have count : Fintype.card J=t-l := by simpa using jc
  have result := score (ι:=J) (by omega) src w D (x v k/a) wp dp rb
  simpa only [count] using result

#print axioms sharp_inverse_prefix_placement
end VolumePaper.MultiEnd
