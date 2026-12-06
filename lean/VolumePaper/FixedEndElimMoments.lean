import VolumePaper.FixedEndIntegerNewton
import VolumePaper.FixedEndElimRootEval

/- Adapted from the local OAI Release061 formalization for the pinned Lean 4.30 project. -/
namespace VolumePaper.FixedEnd.Elimination
open Polynomial Set Filter
open scoped Topology BigOperators Classical
noncomputable section

open Polynomial MvPolynomial Finset
open scoped Classical BigOperators

noncomputable def powerSumPolynomial (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.map (Int.castRingHom ℝ) (integerPowerSum n k)

lemma powerSumPolynomial_eval {n : ℕ} (k : ℕ) (v : Fin n → ℂ) :
    MvPolynomial.aeval (fun i : Fin n => (univ.val.map v).esymm (i.val+1))
      (powerSumPolynomial n k) = ∑ i, v i ^ k := by
  let w := fun i : Fin n => (univ.val.map v).esymm (i.val+1)
  let f := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) v
  let G := MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n => esymm (Fin n) ℤ (i.val+1))
  have eg : f.comp G=MvPolynomial.eval₂Hom (Int.castRingHom ℂ) w := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f,G]
    · intro i
      change f (G (MvPolynomial.X i))=_
      rw [MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
      exact aeval_esymm_eq_multiset_esymm (σ:=Fin n) (R:=ℤ) (S:=ℂ) _ v
  have er : (MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℝ)) =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) w := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  rw [show (fun i : Fin n => (univ.val.map v).esymm (i.val+1))=w by rfl]
  change ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℝ)))
    (integerPowerSum n k)=_
  rw [er,←eg,RingHom.comp_apply,integerPowerSum_eval]
  simp [f,psum]

lemma multiset_enumerate {α : Type*} (s : Multiset α) {n : ℕ} (hn : s.card = n) :
    ∃ v : Fin n → α, Finset.univ.val.map v = s := by
  subst n
  refine ⟨fun i => s.toList.get ⟨i.val,by simp⟩, ?_⟩
  rw [Fin.univ_val_map]
  have he : List.ofFn (fun i : Fin s.card => s.toList.get ⟨i.val,by simp⟩) = s.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [he,Multiset.coe_toList]

noncomputable def rootCoefficient (P : ℝ[X]) (i : Fin P.natDegree) : ℝ :=
  (-1)^(i.val+1) * P.coeff (P.natDegree - (i.val+1)) / P.leadingCoeff

lemma roots_esymm_eq_rootCoefficient {P : ℝ[X]} (hP : P ≠ 0) (i : Fin P.natDegree) :
    (P.map Complex.ofRealHom).roots.esymm (i.val+1) = (rootCoefficient P i : ℂ) := by
  have hcard := splits_iff_card_roots.mp (IsAlgClosed.splits (P.map Complex.ofRealHom))
  have he := coeff_eq_esymm_roots_of_card hcard
    (k := P.natDegree-(i.val+1)) (by rw [natDegree_map]; exact Nat.sub_le _ _)
  have hsub : P.natDegree - (P.natDegree - (i.val+1)) = i.val+1 := by omega
  rw [natDegree_map,hsub,Polynomial.coeff_map,leadingCoeff_map] at he
  simp only [Complex.ofRealHom_eq_coe] at he
  have hl : (P.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hP
  have hpow : ((-1 : ℂ)^(i.val+1))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (i.val+1),pow_mul]
    norm_num
  simp only [rootCoefficient,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one]
  apply (eq_div_iff hl).mpr
  rw [he]
  linear_combination -((P.map Complex.ofRealHom).roots.esymm (i.val+1) * (P.leadingCoeff : ℂ)) * hpow

theorem root_moment_coefficients {P : ℝ[X]} (hP : P ≠ 0) (k : ℕ) :
    (((P.map Complex.ofRealHom).roots.map (fun z => z^k)).sum : ℂ) =
      (MvPolynomial.eval (rootCoefficient P) (powerSumPolynomial P.natDegree k) : ℂ) := by
  obtain ⟨v,hv⟩ := multiset_enumerate (P.map Complex.ofRealHom).roots
    (by simpa using splits_iff_card_roots.mp (IsAlgClosed.splits (P.map Complex.ofRealHom)))
  have he := powerSumPolynomial_eval k v
  rw [hv] at he
  simp_rw [roots_esymm_eq_rootCoefficient hP] at he
  rw [← hv,Multiset.map_map]
  change (∑ i, v i ^ k) = _
  rw [← he,MvPolynomial.aeval_def]
  exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ)
    (rootCoefficient P) (powerSumPolynomial P.natDegree k)).symm

end
end VolumePaper.FixedEnd.Elimination
