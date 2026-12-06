import VolumePaper.MultiEndSharpDiffuseDirect
import VolumePaper.MultiEndSharpDirectMargins

namespace VolumePaper.MultiEnd
open Real Finset Matrix VolumePaper.Model
open scoped BigOperators

/-- For the true prescribed spectrum, a surviving diffuse suffix with
these explicit mass and height bounds contradicts the proposed game budget. -/
theorem sharp_suffix_closure {k p d r l h : ℕ} (v : Fin (k+(p+d))→ℝ) (vp : ∀i,0<v i)
    (hs : Antitone v) {H S A : ℝ} (pay : x v k=H) (H1 : 1≤H) (S1 : 1≤S) (SH : S≤H)
    (lo : 12100*H^2≤r) (high : (r:ℝ)≤12101*H^2) (rk : r+l≤k)
    (weak : (l:ℝ)≤(1+8*H)*S)
    (head : ∀j : Fin (k+(p+d)),j.val<k-l → 8*H≤v j)
    (hn : 0<h) (hlow : 3*sqrt r≤h) (hu : (h:ℝ)≤3*sqrt r+1)
    (suff : 82/100*S≤∑j : Fin d,v ((j.natAdd p).natAdd k))
    (an : 0≤A) (atom : ∀j : Fin d,v ((j.natAdd p).natAdd k)≤A) (small : (r:ℝ)*A≤41/1000*S) : False := by
  have hp : 0<H := by linarith only [H1]
  have sp : 0<S := by linarith only [S1]
  have Hs := le_mul_of_one_le_right hp.le H1
  have hs2 := mul_le_mul_of_nonneg_left SH hp.le
  have hs1 := le_mul_of_one_le_left sp.le H1
  have rp : 6400≤r := by exact_mod_cast (show (6400:ℝ)≤r by nlinarith only [lo,Hs,H1])
  have lr : l≤r := by exact_mod_cast (show (l:ℝ)≤r by nlinarith only [weak,hs2,hs1,lo,sq_nonneg H])
  have total := sum_le_sum (s:=univ) (fun j _=>atom j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have many : 3*r<d := by
    by_contra! few
    have times := mul_le_mul_of_nonneg_right (show (d:ℝ)≤3*r by exact_mod_cast few) an
    nlinarith only [suff,total,times,small,sp]
  obtain ⟨u,dim⟩ : ∃u : ℕ,d=3*r+u := ⟨d-3*r,by omega⟩
  subst d
  have up : 0<u := by omega
  let η := 133/1000*S/r
  have rpos : (0:ℝ)<r := by exact_mod_cast (by omega : 0<r)
  have ep : 0<η := by dsimp only [η]; positivity
  have floor : η ≤ ((∑j : Fin (3*r+u),v ((j.natAdd p).natAdd k))-((3*r:ℕ)+(4*r:ℕ):ℝ)*A)/(4*r:ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp only [η]
    push_cast
    have id : 133/1000*S/(r:ℝ)*(4*r)=4*(133/1000*S) := by field_simp
    rw [id]
    nlinarith only [suff,small,sp]
  have cmp := sharp_diffuse_direct rp hn hlow rk lr up v vp hs (by positivity : 0<8*H) ep head atom floor
  rw [pay] at cmp
  exact (not_lt_of_ge cmp) (direct_suffix_contradiction H1 S1 SH lo high weak hu hn)

#print axioms sharp_suffix_closure
end VolumePaper.MultiEnd
