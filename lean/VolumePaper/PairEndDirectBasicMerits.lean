import VolumePaper.PairEndDirectMean
import VolumePaper.PairEndMoments

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Physical harmonic-prefix merit in the four-parameter proof. This includes
the single-tail-atom case with no remainder. -/
theorem physical_direct_prefix {m : ℕ} (v : Fin (3+m) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (mass : v ((2:Fin 3).castAdd m)+(∑j : Fin m,v (j.natAdd 3))=1) :
    let a := v ((0:Fin 3).castAdd m)
    let b := v ((1:Fin 3).castAdd m)
    let A := v ((2:Fin 3).castAdd m)
    1-A+3*b*A/(b+A*(1+b/a))≤x v 2 := by
  let a := v ((0:Fin 3).castAdd m)
  let b := v ((1:Fin 3).castAdd m)
  let A := v ((2:Fin 3).castAdd m)
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have h := universal_harmonic_prefix 2 m v vp order
  rw [Fin.sum_univ_three] at h
  change (2+1:ℝ)/(a⁻¹+b⁻¹+A⁻¹)+(∑j : Fin m,v (j.natAdd 3))≤x v 2 at h
  have eq : 3*b*A/(b+A*(1+b/a))=3/(a⁻¹+b⁻¹+A⁻¹) := by
    have pos : 0<b+A*(1+b/a) := by positivity
    have pos' : 0<a⁻¹+b⁻¹+A⁻¹ := by positivity
    field_simp [pos.ne',pos'.ne',ap.ne',bp.ne',Ap.ne']; ring
  change 1-A+3*b*A/(b+A*(1+b/a))≤x v 2
  rw [eq]
  change A+(∑j : Fin m,v (j.natAdd 3))=1 at mass
  norm_num at h
  linarith only [h,mass]

/-- Physical deletion merit with the exact second elementary symmetric
polynomial of the remaining tail. -/
theorem physical_direct_deletion {m : ℕ} (v : Fin (1+((m+1)+1)) → ℝ)
    (vp : ∀i,0<v i) (order : Antitone v)
    (mass : (∑j : Fin (m+1),v (j.succ.natAdd 1))=1) :
    let b := v ((0 : Fin ((m+1)+1)).natAdd 1)
    let u := elementary (fun j : Fin (m+1) => v (j.succ.natAdd 1)) 2
    2*(b+u)/(b+1)≤x v 2 := by
  let d := fun i : Fin ((m+1)+1) => v (i.natAdd 1)
  let t := fun j : Fin (m+1) => d j.succ
  let b := d 0
  let u := elementary t 2
  have bp : 0<b := vp _
  have tot : ∑j,d j=b+1 := by rw [Fin.sum_univ_succ,show (∑j : Fin (m+1),d j.succ)=1 from mass]
  have moment := esp_two_moment t univ
  change 2*u=(∑j,t j)^2-∑j,(t j)^2 at moment
  rw [show (∑j,t j)=1 from mass,one_pow] at moment
  have eq := universal_y_singleton d (by rw [tot]; positivity)
  rw [tot,Fin.sum_univ_succ] at eq
  change y d 1=b+1-(b^2+(∑j,(t j)^2))/(b+1) at eq
  have hx := universal_singleton (by omega : 2≤(m+1)+1) d (fun i => vp _)
  change x d 1/y d 1=1 at hx
  have pos := universal_y_positive (by omega : 1<(m+1)+1) d (fun _ => vp _)
  rw [div_eq_iff pos.ne',one_mul] at hx
  have lo := universal_padding 1 ((m+1)+1) 1 (by omega) v vp order
  change x d 1≤x v 2 at lo
  change 2*(b+u)/(b+1)≤x v 2
  apply (le_trans _ lo)
  rw [hx,eq,le_sub_iff_add_le,←add_div,div_le_iff₀ (by positivity)]
  nlinarith only [moment]

end
end VolumePaper.PairEnd

