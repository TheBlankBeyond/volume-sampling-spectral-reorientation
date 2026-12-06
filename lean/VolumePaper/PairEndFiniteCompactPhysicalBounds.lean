import VolumePaper.PairEndFiniteCompactMomentBounds
import VolumePaper.PairEndFiniteReservedThird

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.PairEnd VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem finite_physical_encodings {n : ℕ} (hn : 4≤n) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (p : Fin 4↪Fin n) (B : Box) (d : ℕ) (d2 : 2≤d)
    (sz : (((((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)).card:ℝ)≤(d:ℝ))
    (mass : ∑i∈(univ.erase (p 0)).erase (p 1),v i=1)
    (headOrder : v (p 1)≤v (p 0)) (tailOrder : v (p 3)≤v (p 2)) (gapOrder : v (p 2)≤v (p 1))
    (rest : ∀i∈((((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)),v i≤v (p 3))
    (dom : boxDomain B) (box : inside B ⟨v (p 1),v (p 1)/v (p 0),v (p 2),v (p 3)⟩)
    (denPos : 0<md B.b1 (B.b1+S)+md B.h0 (B.b1+(moments (d+2) B).lower)) :
    let b := v (p 1)
    let U := finiteU d (v (p 2)) (v (p 3))
    let u := espOn v ((univ.erase (p 0)).erase (p 1)) 2
    let q := moments (d+2) B
    y v 2≤3*realUnit (absoluteQuot B q) ∧
      y v 2*((b+U)/(b+u))≤realUnit (relativeQuot B q) ∧
      u≤U ∧ realUnit q.lower≤U ∧ U≤1 := by
  let s := (univ.erase (p 0)).erase (p 1)
  let q := (s.erase (p 2)).erase (p 3)
  let a := v (p 0)
  let b := v (p 1)
  let A := v (p 2)
  let J := v (p 3)
  let h := b/a
  let x : Point := ⟨b,h,A,J⟩
  let u := espOn v s 2
  let t := espOn v s 3
  let U := finiteU d A J
  let V := finiteV d A J
  have a0 : 0<a := vp _
  have b0 : 0<b := vp _
  have h1 : h≤1 := (div_le_one a0).mpr headOrder
  have ei : p 2∈s := by simp [s,p.injective.eq_iff,show (2:Fin 4)≠1 by decide]
  have ej : p 3∈s.erase (p 2) := by
    simp [s,p.injective.eq_iff,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  obtain ⟨R0,u0,u1,t0,uLow,uLow',uU,tHigh⟩ :=
    physical_tail_moment_enclosure v (fun i => (vp i).le) s (p 2) (p 3) ei ej mass tailOrder rest
  have tailmass : A+J+(∑ i∈q,v i)=1 := by
    have e₂ := sum_insert (f:=v) (notMem_erase (p 3) (s.erase (p 2)))
    have e₁ := sum_insert (f:=v) (notMem_erase (p 2) s)
    rw [insert_erase ej] at e₂
    rw [insert_erase ei,mass] at e₁
    change (∑ i∈s.erase (p 2),v i)=J+∑ i∈q,v i at e₂
    linarith only [e₁,e₂]
  have fit : feasible x := by
    refine ⟨gapOrder,tailOrder,?_⟩
    change A+J≤1
    linarith only [tailmass,sum_nonneg (s:=q) (fun i _ => (vp i).le)]
  let w := moments (d+2) B
  have d' : (2:ℝ)≤d := by exact_mod_cast d2
  have sort : ∀i∈q,v i≤a+b+A+J := fun i hi => (rest i hi).trans (by
    have Apos : 0<A := vp _
    dsimp [J];linarith only [a0,b0,Apos])
  have uFinite := finite_two_reserved_moment v vp s (p 2) (p 3) ei ej mass d (by linarith only [d']) sz
  have tFinite := finite_two_reserved_third v vp s (p 2) (p 3) ei ej mass d d' sz
  have m := finite_moment_encoding B x box fit dom d d2
  have flat := finite_flat_moments (A:=A) (J:=J) d' (vp _).le (vp _).le fit.2.2
  have low := (rounded_tail_moment_bounds B x box fit dom u t u0 uLow uLow' tHigh).1
  have rel := relative_encoding B x box dom.1 dom.2.2.1 u t U u0 uFinite flat.2.1 t0 w low m.2.1 (tFinite.trans m.2.2)
  have abs := absolute_encoding B x box b0 dom.2.2.1 U V flat.1 flat.2.1 flat.2.2.1 flat.2.2.2 w m.1 m.2.1 m.2.2 denPos
  have ym := finite_normalized_mean_upper hn v vp p d d' sz sort tailmass
  have absGoal : y v 2≤3*realUnit (absoluteQuot B w) := by
    change y v 2≤3*(b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)) at ym
    change finiteQuot b h U V≤_ at abs
    dsimp [finiteQuot] at abs
    linarith only [ym,show 3*((b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)))=3*(b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)) by ring, mul_le_mul_of_nonneg_left abs (by norm_num : (0:ℝ)≤3)]
  refine ⟨absGoal,?_,uFinite,m.1,flat.2.1⟩
  have ne : p 0≠p 1 := fun h => (by decide : (0:Fin 4)≠1) (p.injective h)
  have ym' := physical_relative_pair_mean v vp (p 0) (p 1) ne mass
  let L := h*(1+u/b)/(1+b)
  let W := h*(b*u+t)/(b*(b+u))
  have eqL : (b+u)/(a*(1+b)) = L := by
    dsimp [L,h]
    field_simp [a0.ne',b0.ne',show 1+b≠0 by positivity]
  have eqW : (b*u+t)/(a*(b+u)) = W := by
    dsimp [W,h]
    field_simp [a0.ne',b0.ne',show b+u≠0 by positivity]
  dsimp only at ym'
  change y v 2≤3*(b+u)/(1+b)*
    min ((1+2*((b+u)/(a*(1+b)))/3)/(1+(b+u)/(a*(1+b))))
      ((1+(b*u+t)/(a*(b+u)))/(1+(b+u)/(a*(1+b)))) at ym'
  rw [eqL,eqW] at ym'
  let M := min ((1+2*L/3)/(1+L)) ((1+W)/(1+L))
  have f0 : 0≤(b+U)/(b+u) := div_nonneg (add_nonneg b0.le flat.1) (add_nonneg b0.le u0)
  have z := mul_le_mul_of_nonneg_right ym' f0
  change y v 2*((b+U)/(b+u))≤(3*(b+u)/(1+b)*M)*((b+U)/(b+u)) at z
  have eq : (3*(b+u)/(1+b)*M)*((b+U)/(b+u))=3*(b+U)/(1+b)*M := by
    field_simp [show b+u≠0 by positivity,show 1+b≠0 by positivity]
  rw [eq] at z
  exact z.trans (by change 3*((b+U)/(1+b))*M≤_ at rel;convert rel using 1 <;> ring)

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

