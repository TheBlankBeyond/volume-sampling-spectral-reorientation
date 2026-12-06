import VolumePaper.MultiEndRidgeBudget
import VolumePaper.MultiEndGaussianWhitening

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- A single physical 4t-row witness simultaneously supports global
whitening and the determinantal ridge inequality on every actual row Gram.
There are no probabilistic or minor-floor inputs. -/
theorem gaussian_physical_ridge_witness {t h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) :
    ∃x : Fin (4*t)→EuclideanSpace ℝ (Fin t),
      (rawColumns x*(rawColumns x)ᵀ-((t:ℝ)/64) • (1 : Square t)).PosSemidef ∧
      ∀{s : ℕ},s≤t → ∀f : Fin s ↪ Fin (4*t),
        let M := rawColumns (x ∘ f)
        let P := Mᵀ*M
        P.PosDef ∧ ∀q d B : ℝ,0<q → 0≤d → q*(P+(q*d) • 1)⁻¹.trace≤B →
          q*((s:ℝ)-h-B*d) ≤ (7/2:ℝ)*B*((t:ℝ)-s+h+B*d) := by
  classical
  obtain ⟨x,white,floors⟩ := gaussian_whitened_raw_witness ht hp size
  refine ⟨x,white,?_⟩
  intro s st f
  let M := rawColumns (x ∘ f)
  let P := Mᵀ*M
  have p := (floors st f).1
  refine ⟨p,?_⟩
  intro q d B hq hd budget
  apply ridge_budget_from_minor_floors st P p (7/2) h q d B (by norm_num) (by exact_mod_cast hp) hq hd _ budget
  intro J
  let e := J.equivFin.symm
  let z : Fin J.card ↪ Fin (4*t) := ⟨fun i => f (e i).val,f.injective.comp (Subtype.val_injective.comp e.injective)⟩
  have cj : J.card≤s := J.card_le_univ.trans_eq (Fintype.card_fin s)
  have bound := (floors (cj.trans st) z).2
  let A := rawColumns (x ∘ z)
  have mat : Aᵀ*A=(principal P J).submatrix e e := rfl
  change (J.card-h:ℕ)/((7/2:ℝ)*(t-J.card+h:ℕ))≤(Aᵀ*A)⁻¹.trace at bound
  rw [mat,inv_submatrix_equiv] at bound
  have tr : ((principal P J)⁻¹.submatrix e e).trace=(principal P J)⁻¹.trace :=
    e.sum_comp (fun i => (principal P J)⁻¹ i i)
  rw [tr,Nat.cast_add,Nat.cast_sub (cj.trans st)] at bound
  apply le_trans _ bound
  have num : (J.card:ℝ)-h≤(J.card-h:ℕ) := by
    by_cases hh : h≤J.card
    · rw [Nat.cast_sub hh]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      push_cast
      exact sub_nonpos.mpr (by exact_mod_cast (by omega : J.card≤h))
  exact div_le_div_of_nonneg_right num (mul_nonneg (by norm_num)
    (add_nonneg (sub_nonneg.mpr (by exact_mod_cast cj.trans st)) (Nat.cast_nonneg h)))

#print axioms gaussian_physical_ridge_witness
end VolumePaper.MultiEnd
