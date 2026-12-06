import VolumePaper.FixedEndDirectTrial
import VolumePaper.UniversalESP

namespace VolumePaper.FixedEnd
open Finset VolumeGeneral VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

private theorem list_esp_nonneg (l : List ℝ) (h : ∀ u∈l,0≤u) (j : ℤ) : 0≤esp l j := by
  induction l generalizing j with
  | nil => simp [esp]; split <;> norm_num
  | cons u l ih =>
    have h' (x) (hx : x∈l) := h x (by simp [hx])
    exact add_nonneg (ih h' j) (mul_nonneg (h u (by simp)) (ih h' (j-1)))

private theorem list_esp_pos (l : List ℝ) (h : ∀ u∈l,0<u) {k : ℕ} (hk : k≤l.length) :
    0<esp l k := by
  have hl := universal_esp_ofFn l.get k
  rw [List.ofFn_get] at hl
  rw [hl]
  exact universal_elementary_positive hk _ (fun j => h _ (List.get_mem l j))

def listMean (l : List ℝ) (k : ℕ) := ((k:ℝ)+1)*(esp l ((k:ℤ)+1)/esp l k)

/-- Losing an arbitrary band of positive spectral mass changes the
physical mean by between zero and (k+1) times the band's mass. -/
theorem finite_band_mean (B H : List ℝ) (hB : ∀ x∈B,0<x) (hH : ∀ x∈H,0<x)
    {k : ℕ} (hk : k≤H.length) :
    listMean H k≤listMean (B++H) k ∧
    listMean (B++H) k≤listMean H k+((k:ℝ)+1)*B.sum := by
  induction B with
  | nil => simp
  | cons w B ih =>
    have bw := hB w (by simp)
    have rest (z) (hz : z∈B) := hB z (by simp [hz])
    obtain ⟨ll,uu⟩ := ih rest
    let T := B++H
    have tp (z) (hz : z∈T) : 0<z := (List.mem_append.mp hz).elim (rest z) (hH z)
    have kn : k≤T.length := by simp only [T,List.length_append]; omega
    have ep := list_esp_pos T tp kn
    let e (j : ℤ) := esp T j
    have nn j : 0≤e j := list_esp_nonneg T (fun z hz => (tp z hz).le) j
    have den : 0<e k+w*e (k-1) := add_pos_of_pos_of_nonneg ep (mul_nonneg bw.le (nn _))
    have orig : 0<e k := ep
    have lw : e ((k:ℤ)+1)/e k≤(e (k+1)+w*e k)/(e k+w*e (k-1)) := by
      apply (div_le_div_iff₀ orig den).mpr
      have cross := esp_cross T (fun z hz => (tp z hz).le) (k:ℤ) k le_rfl
      change e (k-1)*e (k+1)≤e k*e k at cross
      nlinarith only [mul_le_mul_of_nonneg_left cross bw.le]
    have up : (e (k+1)+w*e k)/(e k+w*e (k-1))≤e (k+1)/e k+w := by
      calc
        _ ≤ (e (k+1)+w*e k)/e k := div_le_div_of_nonneg_left
          (add_nonneg (nn _) (mul_nonneg bw.le orig.le)) orig
          (le_add_of_nonneg_right (mul_nonneg bw.le (nn _)))
        _ = _ := by field_simp
    have consMean : listMean ((w::B)++H) k=((k:ℝ)+1)*((e (k+1)+w*e k)/(e k+w*e (k-1))) := by
      simp only [List.cons_append,listMean,esp,add_sub_cancel_right,e,T]
    change listMean H k≤((k:ℝ)+1)*(e (k+1)/e k) at ll
    change ((k:ℝ)+1)*(e (k+1)/e k)≤_ at uu
    rw [consMean,List.sum_cons]
    refine ⟨ll.trans (mul_le_mul_of_nonneg_left lw (by positivity)),?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left up (by positivity : 0≤(k:ℝ)+1),uu]

theorem physical_list_mean {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    listMean (List.ofFn v) k=y v k := by
  unfold listMean y
  rw [show (k:ℤ)+1=((k+1:ℕ):ℤ) by norm_num,universal_esp_ofFn,universal_esp_ofFn]
  ring

end
end VolumePaper.FixedEnd
