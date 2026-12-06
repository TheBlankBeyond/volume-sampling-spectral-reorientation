import VolumePaper.MultiEndWishartIntervalCertificate
import VolumePaper.MultiEndWishartNormalForm

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {β : Type*} [Fintype β] [DecidableEq β]

theorem gaussian_normalized_interval_bound {r s : ℕ} (rp : 0<r) (a b L P : β→ℕ) (g : β→ℝ) (H θ : ℝ)
    (tn : 0≤θ) (dis : ∀c v,c≠v→b c≤a v ∨ b v≤a c)
    (fit : ∀c,a c+L c≤b c ∧ b c<r) (rate : ∀c,0<g c ∧ g c<sqrt r)
    (ridgeFree : ∀c,(L c:ℝ)*s/((r:ℝ)-b c)≤1)
    (integer : ∀c,(θ*sqrt r)*((1/((r:ℝ)-b c))/(g c/sqrt r)^2)≤P c)
    (room : ∀c,2*(P c:ℝ)<(r:ℝ)-b c) :
    standardArray (s+r) r (smallRawTrace (s+r) r (H*sqrt r))≤
      ENNReal.ofReal (exp ((r:ℝ)*(θ*H+∑c,geometricProfileExponent θ (g c) (1/sqrt r)
        ((a c:ℝ)/r) ((b c:ℝ)/r) ((L c:ℝ)/sqrt r) ((s:ℝ)/sqrt r) ((P c:ℝ)/sqrt r)))) := by
  let x := sqrt (r:ℝ)
  have xp : 0<x := Real.sqrt_pos.mpr (by exact_mod_cast rp)
  have sq : x^2=(r:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let q (c : β) := 1-g c/x
  let δ (c : β) := (L c:ℝ)*s/((r:ℝ)-b c)
  have gap (c : β) : 0<(r:ℝ)-b c := sub_pos.mpr (by exact_mod_cast (fit c).2)
  have raw := gaussian_interval_inverse_trace_bound (s:=s) a b L P q δ (H*x) (θ*x) (mul_nonneg tn xp.le) dis fit
    (fun c=>⟨sub_pos.mpr ((div_lt_one xp).mpr (rate c).2),sub_lt_self _ (div_pos (rate c).1 xp)⟩)
    (fun c=>⟨div_nonneg (by positivity) (gap c).le,ridgeFree c⟩) (fun c=>by dsimp [δ]; rw [mul_div_assoc])
    (fun c=>by simpa [q] using integer c) room
  apply raw.trans_eq
  congr 2
  let M (c : β) := ((b c-L c-a c:ℕ):ℝ)*((1-δ c)/((r:ℝ)+s-a c))*
      (((1+q c)-(2+(1-q c)*L c)*exp (-((1-q c)*L c)))/(1-q c))
  let V (c : β) := ((b c-a c:ℕ):ℝ)*(2*(P c:ℝ)*(P c+1)/((r:ℝ)-b c-2*P c))
  change (θ*x)*(H*x-∑c,M c)+(∑c,V c)=_
  rw [mul_sub,mul_add,mul_sum,mul_sum]
  rw [sub_eq_add_neg,add_assoc,←sum_neg_distrib,←sum_add_distrib]
  apply congrArg₂ (·+·)
  · rw [←sq]; ring
  · apply sum_congr rfl
    intro c _
    have f := (fit c).1
    have id := geometric_profile_normal_form (x:=x) (A:=(a c:ℝ)) (B:=(b c:ℝ)) (L:=(L c:ℝ))
      (s:=(s:ℝ)) (p:=(P c:ℝ)) (g:=g c) (θ:=θ) xp (rate c).1
    dsimp only at id
    rw [sq] at id
    dsimp only [M,V,δ,q]
    rw [Nat.cast_sub (by omega : a c≤b c-L c),Nat.cast_sub (by omega : L c≤b c),Nat.cast_sub (by omega : a c≤b c)]
    convert id using 1 <;> ring

#print axioms gaussian_normalized_interval_bound
end VolumePaper.MultiEnd

