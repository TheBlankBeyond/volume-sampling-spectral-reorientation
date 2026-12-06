import VolumePaper.PairEndOrbit
import VolumePaper.PairEndRotate

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model

private def dot3 (a b c : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  a*(u 0*v 0)+b*(u 1*v 1)+c*(u 2*v 2)

private def mix (s : ℝ) (u : Fin 3 → ℝ) (t : ℝ) (v : Fin 3 → ℝ) :=
  fun i => s*u i+t*v i

private theorem dot_mix (a b c s t : ℝ) (u v w : Fin 3 → ℝ) :
    dot3 a b c (mix s u t v) w = s*dot3 a b c u w+t*dot3 a b c v w := by
  dsimp [dot3,mix]; ring

private theorem dot_mix_right (a b c s t : ℝ) (u v w : Fin 3 → ℝ) :
    dot3 a b c w (mix s u t v) = s*dot3 a b c w u+t*dot3 a b c w v := by
  dsimp [dot3,mix]; ring

private theorem dot_comm (a b c : ℝ) (u v : Fin 3 → ℝ) : dot3 a b c u v=dot3 a b c v u := by
  dsimp [dot3]; ring

/-- All three cross-pair merits strictly exceed the equal-pair constant for
an actual orthogonal three-row core with three distinct positive atom weights. -/
theorem strict_distinct_three_atom_core {a b c : ℝ} (hc : 0<c) (hbc : c<b)
    (hab : b<a) (hhi : a≤2/3) (hs : a+b+c=1) :
    ∃ (V : RMat 3 3) (p q r : ℝ), Parseval V ∧ 0<p ∧ 0<q ∧ 0<r ∧ p+q+r=1 ∧
      let C := fun i j => a*(V i 0*V j 0)+b*(V i 1*V j 1)+c*(V i 2*V j 2)
      let E := a*b+a*c+b*c
      let ok := fun i j u t =>
        let M := C i i*C j j-(C i j)^2
        0<M ∧ 2/3<E*(u*C j j+t*C i i)/M
      ok 0 1 p q ∧ ok 0 2 p r ∧ ok 1 2 q r := by
  obtain ⟨U,x,hu,hx,H⟩ := distinct_three_atom_core hc hbc hab hhi hs
  dsimp only at H
  let g := (1/3:ℝ)
  let v := g-b
  let m := g^2-x^2
  let M := g^2-v^2
  let E := a*b+a*c+b*c
  obtain ⟨diag,A,B,D,hm,hmM,hM,hE⟩ := H
  change ∀i,dot3 a b c (U i) (U i)=g at diag
  change dot3 a b c (U 0) (U 1)=x at A
  change dot3 a b c (U 0) (U 2)=x at B
  change dot3 a b c (U 1) (U 2)=v at D
  change 0<m at hm
  change m<M at hmM
  change M<E/2 at hM
  change 2*m+M=E at hE
  have ha' : dot3 a b c (U 1) (U 0)=x := (dot_comm ..).trans A
  obtain ⟨C,S,unit,Hrot⟩ := strict_rotated_minors (v:=v) hx hm hmM (by linarith only [hM,hE]) rfl rfl
  dsimp only at Hrot
  let k := 2*C*S*x
  let d := g+k
  let f := g-k
  let n := d*g-(C*x+S*v)^2
  let N := f*g-(-S*x+C*v)^2
  obtain ⟨_,hn,hN,p,q,r,hp,hq,hr,ht,hm₁,hm₂,hm₃⟩ := Hrot
  change 0<n at hn
  change 0<N at hN
  change 2/3<(2*m+M)*(p*f+q*d)/m at hm₁
  change 2/3<(2*m+M)*(p*g+r*d)/n at hm₂
  change 2/3<(2*m+M)*(q*g+r*f)/N at hm₃
  rw [hE] at hm₁ hm₂ hm₃
  let V : RMat 3 3 := fun i =>
    if i=0 then mix C (U 0) S (U 1) else if i=1 then mix (-S) (U 0) C (U 1) else U 2
  have row0 : V 0=mix C (U 0) S (U 1) := by simp [V]
  have row1 : V 1=mix (-S) (U 0) C (U 1) := by simp [V]
  have row2 : V 2=U 2 := by simp +decide [V]
  have hV : Parseval V := by
    ext i j
    have h := congrArg (fun T : RMat 3 3 => T i j) hu
    change (U.transpose*U) i j=(1 : RMat 3 3) i j at h
    rw [←h]
    simp only [Matrix.mul_apply,transpose_apply,Fin.sum_univ_three,row0,row1,row2,mix]
    nlinarith only [congrArg (fun y : ℝ => y*(U 0 i*U 0 j+U 1 i*U 1 j)) unit]
  have d0 : dot3 a b c (V 0) (V 0)=d := by
    rw [row0,dot_mix,dot_mix_right,dot_mix_right,diag,diag,A,ha']
    dsimp [d,k]; nlinarith only [congrArg (fun y : ℝ => y*g) unit]
  have d1 : dot3 a b c (V 1) (V 1)=f := by
    rw [row1,dot_mix,dot_mix_right,dot_mix_right,diag,diag,A,ha']
    dsimp [f,k]; nlinarith only [congrArg (fun y : ℝ => y*g) unit]
  have d2 : dot3 a b c (V 2) (V 2)=g := by rw [row2,diag]
  have d01 : dot3 a b c (V 0) (V 1)=(C^2-S^2)*x := by
    rw [row0,row1,dot_mix,dot_mix_right,dot_mix_right,diag,diag,A,ha']; ring
  have d02 : dot3 a b c (V 0) (V 2)=C*x+S*v := by rw [row0,row2,dot_mix,B,D]
  have d12 : dot3 a b c (V 1) (V 2)=(-S)*x+C*v := by rw [row1,row2,dot_mix,B,D]
  have inv : d*f-((C^2-S^2)*x)^2=m := by
    dsimp only [d,f,k,m]
    nlinarith only [congrArg (fun y : ℝ => y^2*x^2) unit]
  refine ⟨V,p,q,r,hV,hp,hq,hr,ht,?_⟩
  change (0<dot3 a b c (V 0) (V 0)*dot3 a b c (V 1) (V 1)-(dot3 a b c (V 0) (V 1))^2 ∧ _) ∧ _
  change (0<_ ∧ 2/3<E*(p*dot3 a b c (V 1) (V 1)+q*dot3 a b c (V 0) (V 0))/
    (dot3 a b c (V 0) (V 0)*dot3 a b c (V 1) (V 1)-(dot3 a b c (V 0) (V 1))^2)) ∧
    (0<dot3 a b c (V 0) (V 0)*dot3 a b c (V 2) (V 2)-(dot3 a b c (V 0) (V 2))^2 ∧
      2/3<E*(p*dot3 a b c (V 2) (V 2)+r*dot3 a b c (V 0) (V 0))/
      (dot3 a b c (V 0) (V 0)*dot3 a b c (V 2) (V 2)-(dot3 a b c (V 0) (V 2))^2)) ∧
    (0<dot3 a b c (V 1) (V 1)*dot3 a b c (V 2) (V 2)-(dot3 a b c (V 1) (V 2))^2 ∧
      2/3<E*(q*dot3 a b c (V 2) (V 2)+r*dot3 a b c (V 1) (V 1))/
      (dot3 a b c (V 1) (V 1)*dot3 a b c (V 2) (V 2)-(dot3 a b c (V 1) (V 2))^2))
  rw [d0,d1,d2,d01,d02,d12,inv]
  exact ⟨⟨hm,hm₁⟩,⟨hn,hm₂⟩,hN,hm₃⟩

end VolumePaper.PairEnd

