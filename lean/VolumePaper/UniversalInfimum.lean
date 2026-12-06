import VolumePaper.UniversalPaddingTheorem
import VolumePaper.UniversalESP

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

theorem universal_x_nonnegative {n k : ℕ} (hk : k ≤ n) (v : Fin n → ℝ)
    (hv : ∀ i, 0<v i) : 0 ≤ x v k := by
  have ho : Orthogonal (1 : Square n) := by simp [Orthogonal,Parseval]
  apply x_lower_of_orientation hk v hv 1 ho
  intro I _
  exact (((orientation_posDef v hv 1 ho).inv.submatrix (Subtype.val_injective (p:=fun i => i ∈ Iᶜ))).inv).posSemidef.trace_nonneg

theorem universal_C_le_rho {n k : ℕ} (hk : k<n) (v : Fin n → ℝ) (hv : ∀ i, 0<v i) :
    C n k ≤ rho v k := by
  apply csInf_le _ (show rho v k ∈ {z | ∃ w : Fin n → ℝ, (∀ i,0<w i) ∧ z=rho w k} from
    ⟨v,hv,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact div_nonneg (universal_x_nonnegative hk.le w hw) (universal_y_positive hk w hw).le

/-- Deleting the a largest eigenvalues gives the normalized protective
comparison. The input spectrum may be listed in any order. -/
theorem universal_rho_padding (a r s : ℕ) (hr : s<r) (v : Fin (a+r) → ℝ)
    (hv : ∀ i, 0<v i) :
    ∃ d : Fin r → ℝ, (∀ i, 0<d i) ∧
      ((s+1 : ℝ)/((a:ℝ)+s+1))*rho d s ≤ rho v (a+s) := by
  classical
  let σ := Tuple.sort (fun i => -v i)
  let w := v ∘ σ
  have hmon : Antitone w := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -v i) hij
    exact neg_le_neg_iff.mp h
  let d (i : Fin r) := w (i.natAdd a)
  have hd (i : Fin r) : 0<d i := hv _
  refine ⟨d,hd,?_⟩
  let e := ((Equiv.sumComm (Fin r) (Fin a)).trans (@finSumFinEquiv a r)).trans σ
  let z : Fin r := ⟨0,by omega⟩
  have hx : x d s ≤ x v (a+s) := by
    apply universal_padding_split hr.le (Nat.add_comm a r) e v hv (d z) (hd z)
    · intro i
      apply hmon
      change (z.natAdd a).val ≤ (i.natAdd a).val
      simp [z,Fin.val_natAdd]
    · intro i
      apply hmon
      change (i.castAdd r).val ≤ (z.natAdd a).val
      simp only [Fin.val_castAdd,Fin.val_natAdd,z]
      omega
  have hdel := universal_esp_padding a r s w (fun i => (hv _).le)
  change elementary (v ∘ σ) (a+s+1) *elementary d s ≤ elementary (v ∘ σ) (a+s)* elementary d (s+1) at hdel
  rw [universal_elementary_permute,universal_elementary_permute] at hdel
  have jpos := universal_elementary_positive hr.le d hd
  have kpos := universal_elementary_positive (by omega : a+s≤a+r) v hv
  have jmean := universal_y_positive hr d hd
  have kmean := universal_y_positive (by omega : a+s<a+r) v hv
  let g := (s+1 : ℝ)/((a:ℝ)+s+1)
  have hfactor : g*y v (a+s) ≤ y d s := by
    dsimp only [g,y]
    push_cast
    have h0 : (0:ℝ)<a+s+1 := by positivity
    field_simp [h0.ne',kpos.ne',jpos.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ (s+1:ℝ))]
  have hx0 := universal_x_nonnegative hr.le d hd
  change g*(x d s / y d s) ≤ x v (a+s) / y v (a+s)
  apply (le_div_iff₀ kmean).mpr
  calc
    _ = ((g*y v (a+s))/y d s)*(x d s) := by ring
    _ ≤ 1*x d s := mul_le_mul_of_nonneg_right ((div_le_one jmean).mpr hfactor) hx0
    _ ≤ _ := (one_mul _).le.trans hx

/-- The extremum over all positive spectra obeys the manuscript's dimension
padding comparison, with codimension r-s on both sides. -/
theorem universal_C_padding (a r s : ℕ) (hr : s<r) :
    ((s+1 : ℝ)/((a:ℝ)+s+1))*C r s ≤ C (a+r) (a+s) := by
  apply le_csInf
  · exact ⟨_,fun _ => 1,fun _ => zero_lt_one,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨d,hd,hle⟩ := universal_rho_padding a r s hr v hv
  exact (mul_le_mul_of_nonneg_left (universal_C_le_rho hr d hd) (by positivity)).trans hle

/-- The s=1 padding bound holds for every positive spectrum. -/
theorem universal_two_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k<n) (v : Fin n → ℝ)
    (hv : ∀ i, 0<v i) : 2/(k+1 : ℝ) ≤ rho v k := by
  let a := k-1
  let r := n-a
  obtain ⟨N,hN⟩ : ∃ m, n=a+m := ⟨r,by dsimp [r,a]; omega⟩
  subst n
  have ha : a+1=k := by dsimp [a]; omega
  obtain ⟨d,hd,h⟩ := universal_rho_padding a N 1 (by omega) v hv
  rw [universal_singleton (by omega) d hd,mul_one,ha] at h
  convert h using 1 <;> push_cast <;> dsimp [a] <;> rw [Nat.cast_sub hk] <;> push_cast <;> ring

#print axioms universal_C_padding
#print axioms universal_two_bound
end VolumePaper.Model
