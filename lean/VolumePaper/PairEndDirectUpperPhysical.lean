import VolumePaper.PairEndDirectUpperMomentBounds
import VolumePaper.PairEndDirectUpperRelative

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.PairEnd VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem physical_box_mean_bounds {n : ℕ} (hn : 4≤n) (v : Fin n→ℝ) (vp : ∀ i,0<v i)
    (p : Fin 4↪Fin n) (B : Box)
    (mass : ∑ i∈(univ.erase (p 0)).erase (p 1),v i=1)
    (headOrder : v (p 1)≤v (p 0)) (tailOrder : v (p 3)≤v (p 2))
    (gapOrder : v (p 2)≤v (p 1))
    (rest : ∀ i∈((((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)),v i≤v (p 3))
    (dom : boxDomain B)
    (box : inside B ⟨v (p 1),v (p 1)/v (p 0),v (p 2),v (p 3)⟩) :
    let b := v (p 1)
    let u := espOn v ((univ.erase (p 0)).erase (p 1)) 2
    let U := dustU (v (p 2)) (v (p 3))
    (7:ℝ)/9*y v 2+9/2000≤realUnit (bounds B).absolute ∧
      (7:ℝ)/9*(y v 2*((b+U)/(b+u)))+9/2000≤realUnit (bounds B).relative := by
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
  let U := dustU A J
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
  obtain ⟨low,up,top⟩ := rounded_tail_moment_bounds B x box fit dom u t u0 uLow uLow' tHigh
  obtain ⟨U0,U1,_,_⟩ := dust_moment_bounds (vp (p 2)).le (vp (p 3)).le fit.2.2
  constructor
  · have e := rounded_absolute_dust B x box fit b0 h1 dom.2.2.1 dom.2.2.2.2.1 dom.2.2.2.2.2.2.1
    have yp := direct_normalized_dust_upper hn v vp p tailmass
    have VV : A*J*(1-A-J)+(A+J)*(1-A-J)^2/2+(1-A-J)^3/6=dustV A J := by
      unfold dustV; ring
    have hm : y v 2≤3*dustQuot b h A J := by
      dsimp only at yp
      simpa only [dustQuot,dustU,mul_div_assoc,←VV] using yp
    exact (by linarith only [hm] : (7:ℝ)/9*y v 2+9/2000≤(7:ℝ)/3*dustQuot b h A J+9/2000).trans e
  · have e := rounded_relative_moments B x box dom.1 dom.2.2.1 u t U u0 uU U1 t0 low up top
    have ne : p 0≠p 1 := fun q => (by decide : (0:Fin 4)≠1) (p.injective q)
    have ym := physical_relative_pair_mean v vp (p 0) (p 1) ne mass
    let L := h*(1+u/b)/(1+b)
    let W := h*(b*u+t)/(b*(b+u))
    have eqL : (b+u)/(a*(1+b)) = L := by
      dsimp [L,h]
      field_simp [a0.ne',b0.ne',show 1+b≠0 by positivity]
    have eqW : (b*u+t)/(a*(b+u)) = W := by
      dsimp [W,h]
      field_simp [a0.ne',b0.ne',show b+u≠0 by positivity]
    dsimp only at ym
    change y v 2≤3*(b+u)/(1+b)*
      min ((1+2*((b+u)/(a*(1+b)))/3)/(1+(b+u)/(a*(1+b))))
        ((1+(b*u+t)/(a*(b+u)))/(1+(b+u)/(a*(1+b)))) at ym
    rw [eqL,eqW] at ym
    let M := min ((1+2*L/3)/(1+L)) ((1+W)/(1+L))
    have f0 : 0≤(b+U)/(b+u) := by positivity
    have z := mul_le_mul_of_nonneg_right ym f0
    change y v 2*((b+U)/(b+u))≤(3*(b+u)/(1+b)*M)*((b+U)/(b+u)) at z
    have eq : (3*(b+u)/(1+b)*M)*((b+U)/(b+u))=3*(b+U)/(1+b)*M := by
      field_simp [show b+u≠0 by positivity,show 1+b≠0 by positivity]
    rw [eq] at z
    exact (by linarith only [z] :
      (7:ℝ)/9*(y v 2*((b+U)/(b+u)))+9/2000≤(7:ℝ)/9*(3*(b+U)/(1+b)*M)+9/2000).trans e

#print axioms physical_box_mean_bounds
end
end VolumePaper.PairEnd.DirectCover
