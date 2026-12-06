import VolumePaper.MultiEndWishartDecomposition
import Mathlib.Analysis.SpecificLimits.Normed

namespace VolumePaper.MultiEnd
open Finset Real
open scoped BigOperators

private theorem geometric_filter {r : ℕ} (S : Finset (Fin r)) (f : Fin r→ℕ) {q : ℝ}
    (qn : 0≤q) (qs : q<1) (inj : Set.InjOn f (↑S)) :
    (∑i∈S,q^(f i))≤(1-q)⁻¹ := by
  rw [←sum_image (f:=fun n=>q^n) (g:=f) inj]
  rw [←tsum_geometric_of_lt_one qn qs]
  exact (hasSum_geometric_of_lt_one qn qs).summable.sum_le_tsum _ (fun _ _=>by positivity)

/-- Both log-radius coefficients at a coordinate are bounded by the
product of two convergent geometric series. The pointwise hypothesis
is local to intervals that contain the coordinate. -/
theorem chi_geometric_flux_bound {r : ℕ} (w : Fin r→Fin r→ℝ) (k : Fin r)
    (wn : ∀i j,0≤w i j) {b q : ℝ} (bn : 0≤b) (qn : 0≤q) (qs : q<1)
    (cap : ∀i j,i≤k→k≤j→w i j≤b*q^(j.val-i.val)) :
    chiSuperFlux w k≤chiDiagonalFlux w k ∧ chiDiagonalFlux w k≤b/(1-q)^2 := by
  classical
  constructor
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split_ifs <;> first | rfl | exact wn _ _ | omega
  let L (i : Fin r) := if i≤k then q^(k.val-i.val) else 0
  let R (j : Fin r) := if k≤j then q^(j.val-k.val) else 0
  have left : (∑i,L i)≤(1-q)⁻¹ := by
    dsimp only [L]
    rw [←sum_filter]
    apply geometric_filter _ _ qn qs
    intro i hi j hj eq
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hi hj
    change k.val-i.val=k.val-j.val at eq
    exact Fin.ext (by omega)
  have right : (∑j,R j)≤(1-q)⁻¹ := by
    dsimp only [R]
    rw [←sum_filter]
    apply geometric_filter _ _ qn qs
    intro i hi j hj eq
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hi hj
    change i.val-k.val=j.val-k.val at eq
    exact Fin.ext (by omega)
  have each (i j : Fin r) : (if i≤k ∧ k≤j then w i j else 0)≤ b*L i*R j := by
    by_cases a : i≤k
    · by_cases z : k≤j
      · dsimp only [L,R]
        rw [if_pos ⟨a,z⟩,if_pos a,if_pos z,mul_assoc,←pow_add,
          show k.val-i.val+(j.val-k.val)=j.val-i.val by omega]
        exact cap i j a z
      · simp [L,R,a,z]
    · simp [L,R,a]
  have total := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>each i j))
  simp only [←mul_sum,←sum_mul] at total
  apply total.trans
  have lpos : 0≤∑i,L i := sum_nonneg (fun i _=>by dsimp [L]; split_ifs <;> positivity)
  have rpos : 0≤∑i,R i := sum_nonneg (fun i _=>by dsimp [R]; split_ifs <;> positivity)
  calc
    _ ≤ b*(1-q)⁻¹*(1-q)⁻¹ := mul_le_mul (mul_le_mul_of_nonneg_left left bn) right rpos (by positivity)
    _ = _ := by rw [div_eq_mul_inv,←inv_pow]; ring

#print axioms chi_geometric_flux_bound
end VolumePaper.MultiEnd

