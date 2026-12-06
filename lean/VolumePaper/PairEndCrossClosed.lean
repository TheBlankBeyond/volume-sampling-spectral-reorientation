import VolumePaper.PairEndCross
import Mathlib.Topology.Sequences

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Topology

private def minor {n : ℕ} (A : Square n) (i j : Fin n) :=
  A i i*A j j-A i j*A j i

private theorem minor_pos {n : ℕ} {A : Square n} (hA : A.PosDef) {i j : Fin n} (hij : i≠j) :
    0<minor A i j := by
  let e : Fin 2 → Fin n := ![i,j]
  have he : Function.Injective e := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [e,hij,hij.symm]
  have h := (hA.submatrix he).det_pos
  rw [Matrix.det_fin_two] at h
  exact h

private theorem cross_positive_poly (a : Fin 3 → ℝ) (ha : ∀i,0≤a i) {u : ℝ} (hu : 0<u) :
    ∃ Q : Square 3,Orthogonal Q ∧ ∀i j : Fin 3,i≠j →
      let A := u • (1 : Square 3)+orientation a Q
      2*((∑v,a v)+3*u)*minor A i j ≤
        (elementary a 2+2*u*(∑v,a v)+3*u^2)*(A i i+A j j) := by
  obtain ⟨Q,hQ,H⟩ := three_axis_cross_floor a ha hu
  refine ⟨Q,hQ,?_⟩
  intro i j hij
  let A := u • (1 : Square 3)+orientation a Q
  have hA : A.PosDef := by
    rw [show A=orientation (fun i => a i+u) Q from (orientation_shift a u Q hQ).symm]
    exact orientation_posDef _ (fun i => add_pos_of_nonneg_of_pos (ha i) hu) _ hQ
  have hden : 0<elementary a 2+2*u*(∑v,a v)+3*u^2 := by
    rw [←shifted_triple_mass]
    exact universal_elementary_positive (by decide) _ (fun i => add_pos_of_nonneg_of_pos (ha i) hu)
  have hh := H i j hij
  rw [inverse_trace_pair _ hij] at hh
  have h := (div_le_div_iff₀ hden (minor_pos hA hij)).mp hh
  exact h.trans_eq (mul_comm _ _)

/-- Denominator-cleared physical cross inequalities hold even when all
unreserved diffuse mass vanishes and the limiting core is singular. -/
theorem three_axis_cross_closed (a : Fin 3 → ℝ) (ha : ∀i,0≤a i) {u : ℝ} (hu : 0≤u) :
    ∃ Q : Square 3,Orthogonal Q ∧ ∀i j : Fin 3,i≠j →
      let A := u • (1 : Square 3)+orientation a Q
      2*((∑v,a v)+3*u)*(A i i*A j j-A i j*A j i) ≤
        (elementary a 2+2*u*(∑v,a v)+3*u^2)*(A i i+A j j) := by
  let t (j : ℕ) := u+1/((j:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 u) := by
    simpa [t] using (tendsto_const_nhds (x:=u)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have ht' (j) : 0<t j := add_pos_of_nonneg_of_pos hu (by positivity)
  choose Q hQ H using (fun j => cross_positive_poly a ha (ht' j))
  have hc := ProjectorLimit.compact_parseval 3 3
  letI : FirstCountableTopology (RMat 3 3) := inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  obtain ⟨P,hP,φ,hφ,con⟩ := hc.isSeqCompact (show ∀j,Q j∈{M : Square 3 | Parseval M} from hQ)
  refine ⟨P,hP,?_⟩
  have htφ := ht.comp hφ.tendsto_atTop
  have hC : Continuous (orientation a) :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose
  have hp := hC.continuousAt.tendsto.comp con
  let B (j : ℕ) := t (φ j) • (1 : Square 3)+orientation a (Q (φ j))
  let A := u • (1 : Square 3)+orientation a P
  have hl (i j : Fin 3) : Tendsto (fun k => B k i j) atTop (𝓝 (A i j)) := by
    exact (htφ.mul_const ((1 : Square 3) i j)).add
      ((continuous_apply_apply i j).continuousAt.tendsto.comp hp)
  intro i j hij
  have g₁ := (((htφ.const_mul 3).const_add (∑v,a v)).const_mul 2).mul
    (((hl i i).mul (hl j j)).sub ((hl i j).mul (hl j i)))
  have g₂ := ((((htφ.const_mul 2).mul_const (∑v,a v)).const_add (elementary a 2)).add
    ((htφ.pow 2).const_mul 3)).mul ((hl i i).add (hl j j))
  exact le_of_tendsto_of_tendsto' g₁ g₂ (fun j' => H (φ j') i j hij)

end VolumePaper.PairEnd
