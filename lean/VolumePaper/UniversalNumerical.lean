import VolumePaper.UniversalTransfers
import VolumePaper.UniversalInfimum

namespace VolumePaper.Model
open Finset
open scoped BigOperators

theorem universal_elementary_scale {n : ℕ} (v : Fin n → ℝ) (b : ℝ) (j : ℕ) :
    elementary (fun i => b*v i) j = b^j*elementary v j := by
  unfold elementary
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [prod_mul_distrib]
  simp [(mem_powersetCard.mp hS).2]

/-- Complementary elementary-symmetric ratios under simultaneous inversion
and rescaling of an arbitrary positive spectrum. -/
theorem universal_inverse_ratio {k t : ℕ} (v : Fin (k+1+t) → ℝ) (hv : ∀ i,0<v i)
    (b : ℝ) (hb : 0<b) (w : Fin (k+1+t) → ℝ) (hw : ∀ i,w i=b*(v i)⁻¹) :
    elementary v (k+1)/elementary v k = b*(elementary w t/elementary w (t+1)) := by
  have ew (j : ℕ) (hj : j≤k+1+t) : elementary w j=b^j*(elementary v (k+1+t-j)/(∏ i,v i)) := by
    rw [show w=fun i => b*(v i)⁻¹ from funext hw,universal_elementary_scale,
      elementary_reciprocal hj v (fun i => (hv i).ne')]
  rw [ew t (by omega),ew (t+1) (by omega), show k+1+t-t=k+1 by omega,
    show k+1+t-(t+1)=k by omega,pow_succ]
  have hp := (prod_pos (s:=univ) (fun i _ => hv i)).ne'
  have he := (universal_elementary_positive (by omega : k≤k+1+t) v hv).ne'
  field_simp [hb.ne',hp,he]

/-- The only numerical input in the harmonic-prefix estimate is the bounded
calculation on capped heads containing at most one interior entry. -/
theorem universal_numeric_of_packed (k t : ℕ) (ht : 0<t) (v : Fin (k+1+t) → ℝ)
    (hv : ∀ i,0<v i) (hmono : Antitone v)
    (hpack : ∀ f : Fin (k+1) → ℝ, (∀ i, 0≤f i ∧ f i≤1) →
      (∃ p : Fin (k+1), ∀ i,i≠p → f i=0 ∨ f i=1) → 0<∑ i,f i →
      ((k+1+t : ℝ)/(t+1))*elementary (Fin.append f (fun _ : Fin t => 1)) t ≤
      (((k+1 : ℝ)/(∑ i,f i))+t)*elementary (Fin.append f (fun _ : Fin t => 1)) (t+1)) :
    ((k+1+t : ℝ)/(t+1)) * (elementary v (k+1)/elementary v k) ≤
      (k+1 : ℝ)/(∑ i : Fin (k+1), (v (i.castAdd t))⁻¹) + ∑ j : Fin t, v (j.natAdd (k+1)) := by
  classical
  let p (i : Fin (k+1)) := v (i.castAdd t)
  let q (j : Fin t) := v (j.natAdd (k+1))
  let b := (∑ j,q j)/(t:ℝ)
  let f (i : Fin (k+1)) := b*(p i)⁻¹
  let V := Fin.append p (fun _ : Fin t => b)
  let W := Fin.append f (fun _ : Fin t => (1:ℝ))
  let N := ((k+1+t : ℝ)/(t+1))
  let u := ∑ i,f i
  let G := ((k+1 : ℝ)/u)+t
  letI : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hb : 0<b := div_pos (sum_pos (fun j _ => hv _) univ_nonempty) ht'
  have hq : (∑ j,q j)=t*b := by dsimp [b]; field_simp
  have hbp (i) : b≤p i := by
    apply (div_le_iff₀ ht').mpr
    have hs (j : Fin t) : q j ≤ p i := by
      apply hmono
      change (i.castAdd t).val ≤ (j.natAdd (k+1)).val
      simp only [Fin.val_castAdd,Fin.val_natAdd]; omega
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _ => hs j)
  have hfpos (i) : 0<f i := mul_pos hb (inv_pos.mpr (hv _))
  have hf (i) : 0≤f i ∧ f i≤1 := by
    exact ⟨(hfpos i).le,(mul_inv_le_iff₀ (hv _)).mpr (by simpa using hbp i)⟩
  have hu : 0<u := sum_pos (fun i _ => hfpos i) univ_nonempty
  have hG : 0≤G := add_nonneg (div_nonneg (by positivity) hu.le) (Nat.cast_nonneg _)
  have hN : 0≤N := by dsimp [N]; positivity
  have hV (i) : 0<V i := by
    revert i; apply Fin.addCases <;> simp [V,p,hv,hb]
  have hW (i) : 0<W i := by
    revert i; apply Fin.addCases <;> simp [W,hfpos]
  have horig : Fin.append p q = v := by
    funext i; apply Fin.addCases (motive:=fun i => Fin.append p q i=v i) _ _ i <;> simp [p,q]
  have havg := universal_average_suffix (by omega : k≤k+1+t) p (fun i => hv _) b hb q (fun i => hv _) hq
  rw [horig] at havg
  have hinv : elementary V (k+1)/elementary V k = b*(elementary W t/elementary W (t+1)) := by
    apply universal_inverse_ratio V hV b hb W
    apply Fin.addCases
    · simp [V,W,f]
    · simp [V,W,hb.ne']
  obtain ⟨g,hg,hgs,hgp,hgr⟩ := universal_concentrate_head (t:=t) (by omega) f hf
  let Z := Fin.append g (fun _ : Fin t => (1:ℝ))
  have hZ : 0<elementary Z t := universal_pack_den_pos g (fun i => (hg i).1)
  have hW0 := universal_elementary_positive (by omega : t≤k+1+t) W hW
  have hW1 := universal_elementary_positive (by omega : t+1≤k+1+t) W hW
  have hbase := hpack g hg hgp (hgs ▸ hu)
  rw [hgs] at hbase
  change N*elementary Z t ≤ G*elementary Z (t+1) at hbase
  have hb' : N ≤ G*(elementary Z (t+1)/elementary Z t) := by
    rw [←mul_div_assoc,le_div_iff₀ hZ]; exact hbase
  have hratio : N*(elementary W t/elementary W (t+1)) ≤ G := by
    have h' := hb'.trans (mul_le_mul_of_nonneg_left hgr hG)
    rw [←mul_div_assoc,le_div_iff₀ hW0] at h'
    rw [←mul_div_assoc,div_le_iff₀ hW1]
    exact h'
  have hscale : b*G = (k+1 : ℝ)/(∑ i,(p i)⁻¹) + ∑ j,q j := by
    have hsum : u=b*∑ i,(p i)⁻¹ := by simp [u,f,mul_sum]
    have hs := (sum_pos (s:=(univ : Finset (Fin (k+1)))) (fun i _ => inv_pos.mpr (hv (i.castAdd t))) univ_nonempty).ne'
    dsimp only [G]
    rw [hsum,hq]
    field_simp [hb.ne',hs,p]
    <;> ring
  change N* _ ≤ _
  apply (mul_le_mul_of_nonneg_left havg hN).trans
  change N*(elementary V (k+1)/elementary V k) ≤ _
  rw [hinv,←hscale]
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hratio hb.le])

end VolumePaper.Model
