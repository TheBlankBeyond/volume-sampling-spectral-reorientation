import VolumePaper.PairEndDirectPointMerits
import VolumePaper.PairEndDirectTilt
import VolumePaper.PairEndDirectSoules

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.PairEnd VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

def spectralPoint {m : ℕ} (v : Fin (2+(m+2)) → ℝ) : Point :=
  let a := v ((0 : Fin 2).castAdd (m+2))
  let b := v ((1 : Fin 2).castAdd (m+2))
  ⟨b,b/a,v ((0 : Fin (m+2)).natAdd 2),v ((1 : Fin (m+2)).natAdd 2)⟩

def spectralTail {m : ℕ} (v : Fin (2+(m+2)) → ℝ) (j : Fin (m+2)) := v (j.natAdd 2)

theorem cast_pair_value {m n : ℕ} (e : m=n) (v : Fin n → ℝ) : x (v ∘ Fin.cast e) 2=x v 2 := by subst n;rfl

theorem tail_remainder {m : ℕ} (t : Fin (m+2) → ℝ) (mass : ∑j,t j=1) :
    (∑j : Fin (m+2),if (2 : ℕ)≤(j : ℕ) then t j else 0)=1-t 0-t 1 := by
  simp only [Fin.sum_univ_succ] at mass ⊢
  simp only [Fin.val_zero,Fin.val_succ,Fin.val_one,show ¬2≤0 by decide,show ¬2≤1 by decide,if_false,
    show ∀i : Fin m,2 ≤ i.val+1+1 by intro i;omega,if_true,zero_add,Fin.succ_zero_eq_one] at *
  linarith only [mass]

theorem spectral_prefix_deletion {m : ℕ} (v : Fin (2+(m+2)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑j,spectralTail v j)=1) :
    let p := spectralPoint v
    let u := elementary (spectralTail v) 2
    1-p.a+3*p.b*p.a/(p.b+p.a*(1+p.h))≤x v 2 ∧ 2*(p.b+u)/(p.b+1)≤x v 2 := by
  let t := spectralTail v
  let A := t 0
  let a := v ((0 : Fin 2).castAdd (m+2))
  let b := v ((1 : Fin 2).castAdd (m+2))
  change 1-A+3*b*A/(b+A*(1+b/a))≤x v 2 ∧ 2*(b+elementary t 2)/(b+1)≤x v 2
  constructor
  · let e : 3+(m+1)=2+(m+2) := by omega
    let w := v ∘ Fin.cast e
    have eq (i : Fin (m+1)) : w (i.natAdd 3)=t i.succ := by
      apply congrArg v;apply Fin.ext;simp [Fin.val_natAdd];omega
    have m₁ : w ((2 : Fin 3).castAdd (m+1))+(∑j : Fin (m+1),w (j.natAdd 3))=1 := by
      simp_rw [eq];simpa only [Fin.sum_univ_succ] using mass
    have lo := physical_direct_prefix w (fun _ => vp _) (fun _ _ h => order h) m₁
    change 1-A+3*b*A/(b+A*(1+b/a))≤x w 2 at lo
    simpa only [w,cast_pair_value] using lo
  · let e : 1+((m+2)+1)=2+(m+2) := by omega
    let w := v ∘ Fin.cast e
    have eq : (fun j : Fin (m+2) => w (j.succ.natAdd 1))=t := by
      funext j;apply congrArg v;apply Fin.ext;simp [Fin.val_natAdd];omega
    have m₂ : (∑j : Fin (m+2),w (j.succ.natAdd 1))=1 := by
      change (∑j,(fun k : Fin (m+2) => w (k.succ.natAdd 1)) j)=1
      rw [eq];exact mass
    have lo := physical_direct_deletion w (fun _ => vp _) (fun _ _ h => order h) m₂
    dsimp only at lo
    rw [eq] at lo
    change 2*(b+elementary t 2)/(b+1)≤x w 2 at lo
    simpa only [w,cast_pair_value] using lo

theorem spectral_tilt {m : ℕ} (v : Fin (2+(m+2)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑j,spectralTail v j)=1) (θ : ℝ) (θp : 0≤θ) (θ1 : θ≤1) :
    let p := spectralPoint v
    let q := 1-θ+θ*p.h
    let u := elementary (spectralTail v) 2
    min (2*(p.b+q*u)/(p.b+q)) (p.b/(θ+(1-θ)*p.h)+(1-p.a-p.j))≤x v 2 := by
  let e : (m+2)+2=2+(m+2) := by omega
  let w := v ∘ Fin.cast e
  let t := spectralTail v
  let a := v ((0 : Fin 2).castAdd (m+2))
  let b := v ((1 : Fin 2).castAdd (m+2))
  let q := 1-θ+θ*(b/a)
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Hp : 0<b/a := div_pos bp ap
  have qp : 0<q := by
    rcases eq_or_lt_of_le θp with z|h
    · simp [q,←z]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr θ1) (mul_pos h Hp)
  have d : 0<θ+(1-θ)*(b/a) := by
    rcases eq_or_lt_of_le θp with z|h
    · simpa [←z] using Hp
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr θ1) Hp.le)
  have eq : (fun j : Fin (m+2) => w j.succ.succ)=t := by
    funext j;apply congrArg v;apply Fin.ext;simp [Fin.val_natAdd];omega
  have em (j : Fin (m+2)) : w j.succ.succ=t j := congrFun eq j
  have tw : (∑i : Fin (m+2),w i.succ.succ)=1 := by simp_rw [em];exact mass
  have norm : (Real.sqrt θ)^2+(Real.sqrt (1-θ))^2=1 := by
    rw [Real.sq_sqrt θp,Real.sq_sqrt (sub_nonneg.mpr θ1)];ring
  have lo := physical_direct_tilt (by omega : 0<m+2) w (fun _ => vp _) (fun _ _ h => order h)
    tw (Real.sqrt θ) (Real.sqrt (1-θ)) norm
  dsimp only at lo
  rw [Real.sq_sqrt θp,Real.sq_sqrt (sub_nonneg.mpr θ1),eq] at lo
  simp_rw [em] at lo
  rw [tail_remainder t mass] at lo
  change min (2*((θ/a+(1-θ)/b)⁻¹+elementary t 2)/((θ/a+(1-θ)/b)⁻¹+1))
    (a*b/(a*θ+b*(1-θ))+(1-t 0-t 1))≤x w 2 at lo
  have h : θ/a+(1-θ)/b=q/b := by dsimp [q];field_simp;ring
  have k : a*b/(a*θ+b*(1-θ))=b/(θ+(1-θ)*(b/a)) := by field_simp
  rw [h,inv_div,k] at lo
  have j : 2*(b/q+elementary t 2)/(b/q+1)=2*(b+q*elementary t 2)/(b+q) := by field_simp
  rw [j] at lo
  simpa only [w,cast_pair_value] using lo

end
end VolumePaper.PairEnd.DirectCover
