import VolumePaper.PairEndSortedPatterns
import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

def reserveSlice {n : ℕ} (w : Fin n → ℝ) (R D : ℕ) (hn : 3+R+D=n) (i : Fin R) : ℝ :=
  w ⟨3+i.val,by have := i.isLt; omega⟩

theorem slices_sum {n R D : ℕ} (hn : 3+R+D=n) (w : Fin n → ℝ) (f : ℝ → ℝ) :
    (∑i,f (w i))=(∑i,f (leadingThree w (by omega) i))+
      (∑i,f (reserveSlice w R D hn i))+(∑i,f (diffuseSlice w R D hn i)) := by
  subst n
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  rfl

theorem slice_prefix_estimates {k R D : ℕ} (hn : 3+R+D=k+2) (hD : 0<D)
    (w : Fin (k+2) → ℝ) (hw : ∀i,0<w i) (hs : ∑i,w i=1) (ho : Antitone w) :
    let a := leadingThree w (by omega)
    let v := reserveSlice w R D hn
    let b := diffuseSlice w R D hn
    let δ := b ⟨0,hD⟩
    let W := ∑i,v i
    let e := elementary w 2
    (∑i,a i)+W+(∑i,b i)=1 ∧ 0≤W ∧ W≤1 ∧ 0≤e ∧ e≤1 ∧
      (1-a 0)≤2*e ∧ δ≤((R:ℝ)+1)⁻¹ ∧
      1-(a 0)^2-(a 1)^2-(a 2)^2-W*min (a 2) W-δ≤2*e := by
  let a := leadingThree w (show 3≤k+2 by omega)
  let v := reserveSlice w R D hn
  let b := diffuseSlice w R D hn
  let W := ∑i,v i
  let U := ∑i,b i
  let δ := b ⟨0,hD⟩
  let e := elementary w 2
  have H := slices_sum hn w id
  change (∑i,w i)=(∑i,a i)+W+U at H
  rw [hs] at H
  have ha (i) : 0≤a i := (hw _).le
  have hv (i) : 0≤v i := (hw _).le
  have hb (i) : 0≤b i := (hw _).le
  have A : 0≤∑i,a i := sum_nonneg (fun i _ => ha i)
  have V : 0≤W := sum_nonneg (fun i _ => hv i)
  have B : 0≤U := sum_nonneg (fun i _ => hb i)
  have hδ : 0≤δ := hb _
  have maxA (i : Fin (k+2)) : w i≤a 0 := ho (Fin.zero_le _)
  have lower (i : Fin R) : δ≤v i := ho (show (⟨3+i.val,by omega⟩ : Fin (k+2))≤⟨3+R+0,by omega⟩
    from by have := i.isLt; change 3+i.val≤3+R+0; omega)
  have hres (i : Fin R) : v i≤a 2 := ho (by change 2≤3+i.val; omega)
  have hbulk (i : Fin D) : b i≤δ := ho (by change 3+R+0≤3+R+i.val; omega)
  have Hs := esp_two_moment w univ
  change 2*e=(∑i,w i)^2-∑i,(w i)^2 at Hs
  rw [hs,one_pow] at Hs
  have hmax : (∑i,(w i)^2)≤a 0 := calc
    _ ≤ ∑i,a 0*w i := sum_le_sum (fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (maxA i) (hw i).le)
    _ = _ := by rw [←mul_sum,hs,mul_one]
  have sumsq : 0≤∑i,(w i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  have hR : (R:ℝ)*δ≤W := by simpa [W] using (sum_le_sum (s:=(univ : Finset (Fin R))) (fun i _ => lower i))
  have δU : δ≤U := single_le_sum (fun i _ => hb i) (mem_univ (⟨0,hD⟩ : Fin D))
  have hV₂ : (∑i,(v i)^2)≤W*min (a 2) W := by
    rw [show W*min (a 2) W=∑i,v i*min (a 2) W from sum_mul ..]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_min (hres i) (single_le_sum (fun j _ => hv j) (mem_univ i))) (hv i)
  have hB₂ : (∑i,(b i)^2)≤δ := calc
    _ ≤ ∑i,b i*δ := sum_le_sum (fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hbulk i) (hb i))
    _ = U*δ := (sum_mul ..).symm
    _ ≤ δ := mul_le_of_le_one_left hδ (by linarith only [H,A,V])
  have sqsum := slices_sum hn w (fun z => z^2)
  change (∑i,(w i)^2)=(∑i,(a i)^2)+(∑i,(v i)^2)+(∑i,(b i)^2) at sqsum
  rw [Fin.sum_univ_three] at sqsum
  refine ⟨H.symm,V,by linarith only [H,A,B],(universal_elementary_positive (by omega) w hw).le,
    by linarith only [Hs,sumsq],by linarith only [Hs,hmax],?_,?_⟩
  · change δ≤((R:ℝ)+1)⁻¹
    rw [←one_div,le_div_iff₀ (by positivity)]
    linarith only [H,A,hR,δU]
  · change 1-(a 0)^2-(a 1)^2-(a 2)^2-W*min (a 2) W-δ≤2*e
    linarith only [Hs,sqsum,hB₂,hV₂]

end VolumePaper.PairEnd
