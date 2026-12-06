import VolumePaper.MultiEndGaussianRepeatedRidge
import VolumePaper.MultiEndPopulation
import VolumePaper.MultiEndReserveDebit
import VolumePaper.MultiEndCompressed

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Replicate the Gaussian prefix within a harmonic reserve. The physical budget
charges both missed reserve rows and repeated active observations. -/
theorem gaussian_reserved_prefix_placement {n k r p u t l h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) (kl : k≤n) (lt : l≤t)
    (room : (t-l)+u≤n-k) (pop : 4*t≤t+r)
    (f : Fin (t+r) ⊕ Fin (p+u) ≃ Fin n) (v : Fin n → ℝ) (vp : ∀j,0<v j)
    {w c d : ℝ} (wp : 0<w) (cp : 0<c) (dp : 0<d)
    (mean : d*(∑i : Fin p,(v (f (.inr (i.castAdd u))))⁻¹)≤p)
    (tail : ∀j : Fin t,(v (f (.inl (j.castAdd r))))⁻¹≤w)
    (head : ∀j : Fin r,(v (f (.inl (j.natAdd t))))⁻¹≤c) :
    let a : ℝ := ((t+r)/(4*t):ℕ)
    let D : ℝ := c*((t+r+4*t-1)/(4*t):ℕ)
    let B := x v k/a
    (((t:ℝ)/128)/w)*(((t-l:ℕ):ℝ)-x v k/d-h-2*B*D) ≤
      (7/2:ℝ)*B*((t:ℝ)-(t-l:ℕ)+x v k/d+h+2*B*D) := by
  classical
  let a : ℝ := ((t+r)/(4*t):ℕ)
  let D : ℝ := c*((t+r+4*t-1)/(4*t):ℕ)
  have np : 0<4*t := by omega
  have ap : 0<a := by dsimp only [a]; exact_mod_cast Nat.div_pos pop np
  have ceil : 0<(t+r+4*t-1)/(4*t) := Nat.div_pos (by omega) np
  have Dp : 0<D := mul_pos cp (by exact_mod_cast ceil)
  obtain ⟨U,pu,score⟩ := gaussian_repeated_row_ridge ht hp size
  obtain ⟨q,⟨e⟩,qp,pops⟩ := balanced_populations np pop
  let tag (j : Fin (t+r)) := (e.symm j).1
  let V : RMat (t+r) t := fun j i => U (tag j) i/Real.sqrt (q (tag j))
  have parse : Parseval V := population_lift q qp e U pu
  let active (j : Fin (t+r)) := v (f (.inl j))
  obtain ⟨O,ho,_,pay⟩ := inverse_scaled_selection active (fun _ => vp _) V parse wp.le cp.le tail head
  obtain ⟨J,jc,miss,budget⟩ := reserve_minor_at_game_budget (a:=t-l) kl room f v vp O ho dp mean
  let src (j : J) := tag j.val
  let z (i : J) := Real.sqrt (q (src i))
  have pp (i : J) : 0<z i := Real.sqrt_pos.mpr (by exact_mod_cast qp (src i))
  have sq (i : J) : (z i)^2=q (src i) := Real.sq_sqrt (Nat.cast_nonneg _)
  have test := pay J z a D ap.le Dp pp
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
  have ct : Fintype.card J=J.card := Fintype.card_coe _
  have result := score (ι:=J) (by omega) src w D (x v k/a) wp Dp rb
  rw [ct] at result
  rw [Nat.cast_sub jc,mul_comm,←le_div_iff₀ dp] at miss
  have xpos : 0≤x v k := by
    have pr : (D • (1 : Matrix J J ℝ)+w • (R*Rᵀ)).PosDef :=
      (Matrix.PosDef.one.smul Dp).add_posSemidef ((posSemidef_self_mul_conjTranspose R).smul wp.le)
    simpa using (le_div_iff₀ ap).mp (pr.inv.posSemidef.trace_nonneg.trans rb)
  have bp : 0≤x v k/a := div_nonneg xpos ap.le
  apply (mul_le_mul_of_nonneg_left (show ((t-l:ℕ):ℝ)-x v k/d-h-2*(x v k/a)*D≤
    J.card-h-2*(x v k/a)*D by linarith only [miss]) (by positivity : 0≤((t:ℝ)/128)/w)).trans
  exact result.trans (mul_le_mul_of_nonneg_left (by linarith only [miss])
    (mul_nonneg (by norm_num) bp))

#print axioms gaussian_reserved_prefix_placement
end VolumePaper.MultiEnd
