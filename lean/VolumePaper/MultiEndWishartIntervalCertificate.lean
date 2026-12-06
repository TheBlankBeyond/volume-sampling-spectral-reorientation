import VolumePaper.MultiEndWishartProfile
import VolumePaper.MultiEndWishartBands

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Explicit finite interval certificate. The upper bound contains only
the block lengths, the dimension and excess, and the chosen geometric
parameters. -/
theorem gaussian_interval_inverse_trace_bound {r s : ℕ} (a b L P : β→ℕ) (q δ : β→ℝ) (h t : ℝ)
    (tn : 0≤t) (dis : ∀c v,c≠v→b c≤a v ∨ b v≤a c)
    (fit : ∀c,a c+L c≤b c ∧ b c<r) (geo : ∀c,0<q c ∧ q c<1)
    (delta : ∀c,0≤δ c ∧ δ c≤1) (small : ∀c,L c*((s:ℝ)/((r:ℝ)-b c))≤δ c)
    (integer : ∀c,t*((1/((r:ℝ)-b c))/(1-q c)^2)≤P c)
    (room : ∀c,2*(P c:ℝ)<(r:ℝ)-b c) :
    standardArray (s+r) r (smallRawTrace (s+r) r h)≤ENNReal.ofReal (exp
      (t*(h-∑c,((b c-L c-a c:ℕ):ℝ)*((1-δ c)/((r:ℝ)+s-a c))*
          (((1+q c)-(2+(1-q c)*L c)*exp (-((1-q c)*L c)))/(1-q c)))+
       ∑c,((b c-a c:ℕ):ℝ)*(2*(P c:ℝ)*(P c+1)/((r:ℝ)-b c-2*P c)))) := by
  classical
  let A (c : β) := bandPositions r (a c) (b c-L c)
  have lims (c : β) : a c<r ∧ b c<r := by have hc := fit c; omega
  have rows (c : β) (i : Fin r) (hi : i∈A c) : a c ≤ i.val ∧ i.val+L c≤b c := by
    have v := (mem_band_positions i).mp hi
    exact ⟨v.1,by omega⟩
  have own (c : β) (i : Fin r) (hi : i∈A c) : intervalOwner a b i=some c :=
    (interval_owner_iff _ _ dis _ _).mpr ⟨(rows c i hi).1,by have v := (mem_band_positions i).mp hi; omega⟩
  have keep (c : β) (i : Fin r) (hi : i∈A c) (k : Fin r) (ik : i≤k) (bound : k.val < i.val+L c) :
      intervalOwner a b k=some c := by
    apply (interval_owner_iff _ _ dis _ _).mpr
    have v := rows c i hi
    omega
  have raw := gaussian_disjoint_profile_chernoff (s:=s) (intervalOwner a b) A a b L P q δ h t tn lims rows own keep
    (fun k c z=>((interval_owner_iff _ _ dis k c).mp z).2) geo delta small integer room
  rw [interval_owner_sum a b dis (fun c=>(fit c).2.le)] at raw
  apply raw.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ tn
  apply sub_le_sub_left
  apply sum_le_sum
  intro c _
  have card : (A c).card=b c-L c-a c := card_band_positions _ _ _ (by have hc := fit c; omega)
  rw [card]
  have den : 0<(r:ℝ)+s-a c := sub_pos.mpr (by exact_mod_cast (by have hc := fit c; omega : a c<r+s))
  exact mul_le_mul_of_nonneg_left (geometric_tangent_mass_floor (geo c).1.le (geo c).2 (L c))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr (delta c).2) den.le))

#print axioms gaussian_interval_inverse_trace_bound
end VolumePaper.MultiEnd

