import VolumePaper.FixedEndInverseWalshOrder
import VolumePaper.FixedEndInverseWalshSpace
import Mathlib.FieldTheory.Finite.GaloisField

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

theorem bounded_character_prefix {a b : ℕ} :
    ∃ E : Fin (2^a) ≃ BinaryCube a,∀ (χ : BinaryCube a → ℝ),
      (∀ x y,χ (x+y)=χ x*χ y) → (∀ x,(χ x)^2=1) → (∃ x,χ x≠1) → ∀ j,
      |characterPrefix E χ j|≤((2:ℝ)^b)^2+2^b+(2:ℝ)^a/Real.sqrt ((2:ℝ)^b) := by
  have cardC (c : ℕ) : Fintype.card (BinaryCube c)=2^c := by simp [BinaryCube,ZMod.card]
  by_cases small : a≤b+b
  · let E := (Fintype.equivFinOfCardEq (cardC a)).symm
    refine ⟨E,fun χ hadd hsign hn j => ?_⟩
    have bound (i : Fin (2^a)) : |if i.val<j then χ (E i) else 0|≤1 := by
      split_ifs
      · apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        rw [sq_abs,hsign,one_pow]
      · norm_num
    have size : (2:ℝ)^a≤((2:ℝ)^b)^2 := by
      rw [sq,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) small
    have H := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun i _ => bound i))
    apply (show |characterPrefix E χ j|≤(2:ℝ)^a by simpa [characterPrefix] using H).trans
    linarith only [size,show 0≤(2:ℝ)^b by positivity,show 0≤(2:ℝ)^a/Real.sqrt ((2:ℝ)^b) by positivity]
  let d := a-b
  have bd : b<d := by dsimp [d]; omega
  have ad : b+d=a := by dsimp [d]; omega
  have dp : d≠0 := by omega
  let F := GaloisField 2 d
  let T := BinaryCube b
  letI : Fintype F := Fintype.ofFinite F
  have cf : Fintype.card F=2^d := (show Nat.card F=Fintype.card F from Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 d dp)
  have ct : Fintype.card T=2^b := cardC b
  have dim : Module.finrank (ZMod 2) (T × F)=a := by
    rw [Module.finrank_prod,Module.finrank_fin_fun,GaloisField.finrank 2 dp,ad]
  let D : (T × F) ≃ₗ[ZMod 2] BinaryCube a := (Module.finBasisOfFinrankEq (ZMod 2) (T × F) dim).equivFun
  have less : Fintype.card T<Fintype.card F := by
    rw [ct,cf]
    exact Nat.pow_lt_pow_right (by decide) bd
  have enough : Fintype.card T≤Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨α⟩ := Function.Embedding.nonempty_iff_card_le.mpr enough
  let α' : T ↪ F := ⟨fun t => (α t:F),fun _ _ h => α.injective (Units.ext h)⟩
  obtain ⟨R,hR⟩ := field_character_order α' (fun t => (α t).ne_zero)
  have dimcard : Fintype.card F*Fintype.card T=2^a := by rw [cf,ct,←pow_add,Nat.add_comm,ad]
  let R' : T × F ≃ Fin (2^a) := R.trans (finCongr dimcard)
  let E := R'.symm.trans D.toEquiv
  refine ⟨E,?_⟩
  intro χ hadd hsign hn j
  let φ := χ ∘ D
  have addφ x y : φ (x+y)=φ x*φ y := by simp [φ,hadd]
  have non : ∃ x,φ x≠1 := by obtain ⟨x,hx⟩ := hn; exact ⟨D.symm x,by simpa [φ] using hx⟩
  have lift : characterPrefix E χ j=∑ x : T × F,if (R' x).val<j then φ x else 0 := by
    rw [characterPrefix,←Equiv.sum_comp R' (fun i : Fin (2^a) => if i.val<j then χ (E i) else 0)]
    simp [E,φ]
  rw [lift]
  by_cases hj : j<2^a
  · let z := R'.symm ⟨j,hj⟩
    have eq (x : T × F) : (R' x).val<j ↔ R x<R z := by
      change (R' x).val<j ↔ (R' x).val<(R' z).val
      simp [z]
    simp_rw [eq]
    have B := hR φ addφ (fun x => hsign _) non z
    have val : (Fintype.card F:ℝ)*Real.sqrt (Fintype.card T)+(Fintype.card T:ℝ)=
        (2:ℝ)^d*Real.sqrt ((2:ℝ)^b)+2^b := by simp [ct,cf]
    rw [val] at B
    have rt : 0<Real.sqrt ((2:ℝ)^b) := by positivity
    have ratio : (2:ℝ)^d*Real.sqrt ((2:ℝ)^b)=(2:ℝ)^a/Real.sqrt ((2:ℝ)^b) := by
      rw [eq_div_iff rt.ne',mul_assoc,Real.mul_self_sqrt (by positivity),←pow_add,Nat.add_comm,ad]
    rw [ratio] at B
    linarith only [B,sq_nonneg ((2:ℝ)^b)]
  · have all (x : T × F) : (R' x).val<j := (R' x).isLt.trans_le (le_of_not_gt hj)
    simp only [all,if_true,sign_character_sum φ addφ non,abs_zero]
    positivity

end
end VolumePaper.FixedEnd

