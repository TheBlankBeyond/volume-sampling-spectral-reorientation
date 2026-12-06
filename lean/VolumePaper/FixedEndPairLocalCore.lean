import VolumePaper.FixedEndPairLocalScalar
import VolumePaper.FixedEndPairLocalMatrix

namespace VolumePaper.FixedEnd.PairLocal
open Matrix VolumePaper.Model

def occupancy (P h : ℝ) (i : Fin 3) : ℝ := if i=0 then P else h

/-- The three actual cross-pair costs agree at one orthogonal covariance
with the supplied three eigenvalues. Their common merit has an explicit
uniform loss of at most three times the smallest eigenweight. -/
theorem normalized_inverse_head_core {h P u v c : ℝ}
    (hl : 332/1000≤h) (hh : h≤334/1000) (pl : 332/1000≤P) (ph : P≤334/1000)
    (psum : P+2*h=1) (vl : 49/100≤v) (vh : v≤51/100)
    (cl : 0≤c) (ch : c≤1/100) (hs : u+v+c=1)
    (order : (P≥h → u≤v) ∧ (P<h → v≤u)) :
    ∃ (Q : Square 3) (d V : ℝ),Orthogonal Q ∧ d∈Set.Icc (1/4:ℝ) (5/12) ∧ |d-1/3|≤|crossEquation (P/h) v (u*c/v) (1/3)| ∧ 0<V ∧
      let K := orientation ![u,v,c] Q
      (∀ i,K i i=if i=0 then d else (1-d)/2) ∧
      (∀ i j,i≠j → twoMinor K i j=if i=0 ∨ j=0 then (u*c+v*d)/2 else v*(u+c-d)) ∧
      (∀ i j,i≠j → 0<twoMinor K i j ∧ occupancy P h i*K j j+occupancy P h j*K i i=V*twoMinor K i j) ∧
      (1+PairEnd.occupancyRoot h P)/2-3*c≤(u*v+u*c+v*c)*V := by
  obtain ⟨d,D,cd,du,dist,cost,target⟩ := local_inverse_equalizer hl hh pl ph psum vl vh cl ch hs order
  obtain ⟨Q,ho,diag,minor⟩ := symmetric_head_orbit (v:=v) cd du
  let K := orientation ![u,v,c] Q
  let a := v*(u+c-d)
  let b := (u*c+v*d)/2
  have up : 0<u := by linarith only [du,D.1]
  have vp : 0<v := by linarith only [vl]
  have dp : 0<d := by linarith only [D.1]
  have ap : 0<a := mul_pos vp (by linarith)
  have bp : 0<b := div_pos (add_pos_of_nonneg_of_pos (mul_nonneg up.le cl) (mul_pos vp dp)) (by norm_num)
  let V := h*(1-d)/a
  have Vp : 0<V := div_pos (mul_pos (by linarith) (by linarith only [D.2])) ap
  have Va : V*a=h*(1-d) := div_mul_cancel₀ _ ap.ne'
  have Vb : V*b=P*((1-d)/2)+h*d := by
    dsimp only [V,b,a]
    field_simp [vp.ne',show u+c-d≠0 by linarith]
    linarith only [cost]
  have VD : (u*v+u*c+v*c)*V=1-h-(P-h)*d := by
    have eq : u*v+u*c+v*c=a+2*b := by dsimp [a,b]; ring
    rw [eq]
    nlinarith only [Va,Vb,psum,congrArg (fun x : ℝ => d*x) psum]
  refine ⟨Q,d,V,ho,D,dist,Vp,?_,minor,?_,by rwa [VD]⟩
  · simpa only [hs] using diag
  · intro i j ne
    rw [minor i j ne,diag i,diag j,hs]
    by_cases iz : i=0
    · have jz : j≠0 := fun e => ne (iz.trans e.symm)
      simpa [occupancy,iz,jz,b] using And.intro bp Vb.symm
    by_cases jz : j=0
    · simpa [occupancy,iz,jz,b,add_comm] using And.intro bp Vb.symm
    · simp only [iz,jz,false_or,if_false,occupancy]
      exact ⟨ap,by linarith only [Va]⟩

end VolumePaper.FixedEnd.PairLocal

