import VolumePaper.FixedEndAlgebraicCuts
import VolumePaper.FixedEndEffectiveBoundedCuts
import VolumePaper.FixedEndEffectiveFinitePrefix

namespace VolumePaper.FixedEnd
open Filter VolumePaper.Model
open scoped Topology

/-- A real number whose open upper cut has an integer-polynomial sign
description is algebraic. The open endpoint need not satisfy the formula. -/
theorem IntPolynomialSign.algebraic_of_upper_cut (S : IntPolynomialSign) (x : ℝ)
    (cut : ∀ t,S.holds t ↔ x<t) : IsAlgebraic ℤ x := by
  by_contra tr
  have nx : ¬S.holds x := fun h => (lt_irrefl x) ((cut x).mp h)
  have near := (S.locally_constant_of_transcendental x tr).mono (fun y h => fun hy => nx (h.mp hy))
  obtain ⟨e,ep,ball⟩ := Metric.mem_nhds_iff.mp near
  have small : x+e/2∈Metric.ball x e := by
    rw [Metric.mem_ball,Real.dist_eq,show x+e/2-x=e/2 by ring,abs_of_pos (by positivity)]
    linarith
  exact ball small ((cut _).mpr (by linarith))

/-- The analytic finite trial games have algebraic values as soon as
their displayed univariate cuts have been eliminated. -/
theorem bounded_infima_algebraic_of_eliminated_cuts {k : ℕ} (hk : 0<k) (R S : ℕ)
    (d i : IntPolynomialSign)
    (direct : ∀ t,d.holds t ↔ 1<t ∨ ∃ (r : Fin (R+1)) (a : Fin r.val→ℝ),0<r.val ∧
        (∀ j,0<a j) ∧ Antitone a ∧ directPolynomialTrial k a t)
    (inv : ∀ t,i.holds t ↔ ∃ (r : Fin (S+1)) (a : Fin r.val→ℝ),
        (∀ j,0<a j) ∧ inversePolynomialTrial k a t) :
    IsAlgebraic ℤ (directInfimum k (Set.Iic R)) ∧ IsAlgebraic ℤ (inverseInfimum k (Set.Iic S)) :=
  ⟨d.algebraic_of_upper_cut _ (fun t => (direct t).trans ((bounded_infimum_polynomial_cuts hk R t).1).symm),
   i.algebraic_of_upper_cut _ (fun t => (inv t).trans ((bounded_infimum_polynomial_cuts hk S t).2).symm)⟩

theorem finite_physical_algebraic_of_eliminated_cut {n k : ℕ} (hk : k<n) (s : IntPolynomialSign)
    (cut : ∀ t,s.holds t ↔ ∃ w : Fin n→ℝ,(∀ i,0<w i) ∧
      ¬finitePhysicalSuperlevel (matchedPositions (Fin.castLEEmb hk.le)) w t) :
    IsAlgebraic ℤ (C n k) :=
  s.algebraic_of_upper_cut _ (fun t => (cut t).trans ((finite_physical_polynomial_cuts hk t).1).symm)

end VolumePaper.FixedEnd

