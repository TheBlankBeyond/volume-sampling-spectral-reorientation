import VolumePaper.PairEndOrbitMerit

namespace VolumePaper.PairEnd
open Filter
open scoped Topology

private noncomputable def rotC (z : ℝ) := (1-z^2)/(1+z^2)
private noncomputable def rotS (z : ℝ) := 2*z/(1+z^2)

private theorem rot_unit (z : ℝ) : (rotC z)^2+(rotS z)^2=1 := by
  dsimp [rotC,rotS]
  field_simp
  ring

/-- Slightly rotating the first two rows of the constant-diagonal core
gives three simultaneous strict costs. The sine and cosine are rational
functions of a positive local parameter. -/
theorem strict_rotated_minors {x v m M : ℝ} (hx : 0<x) (hm : 0<m) (hmM : m<M)
    (htri : M<2*m) (hmv : m=(1/3:ℝ)^2-x^2) (hMv : M=(1/3:ℝ)^2-v^2) :
    ∃ C S : ℝ, C^2+S^2=1 ∧
      let k := 2*C*S*x
      let d := 1/3+k
      let f := 1/3-k
      let g := (1/3:ℝ)
      let n := d*g-(C*x+S*v)^2
      let N := f*g-(-S*x+C*v)^2
      0<m ∧ 0<n ∧ 0<N ∧ ∃ p q r : ℝ, 0<p ∧ 0<q ∧ 0<r ∧ p+q+r=1 ∧
        2/3<(2*m+M)*(p*f+q*d)/m ∧ 2/3<(2*m+M)*(p*g+r*d)/n ∧
        2/3<(2*m+M)*(q*g+r*f)/N := by
  let g := (1/3:ℝ)
  let k (z : ℝ) := 2*rotC z*rotS z*x
  let d (z : ℝ) := g+k z
  let f (z : ℝ) := g-k z
  let n (z : ℝ) := d z*g-(rotC z*x+rotS z*v)^2
  let N (z : ℝ) := f z*g-(-rotS z*x+rotC z*v)^2
  have hg : 0<g := by norm_num [g]
  have small : ∀ᶠ z : ℝ in 𝓝 0,
      k z<g ∧ 0<n z ∧ 0<N z ∧ n z<N z ∧ m<n z+N z ∧
      d z*N z<g*m+f z*n z ∧ f z*n z<g*m+d z*N z ∧ g*m<f z*n z+d z*N z := by
    have pos (F : ℝ → ℝ) (hF : ContinuousAt F 0) (hp : 0<F 0) : ∀ᶠ z in 𝓝 0, 0<F z :=
      (tendsto_order.1 hF).1 _ hp
    let A (z : ℝ) := min (min (g-k z) (n z)) (min (N z) (N z-n z))
    let B (z : ℝ) := min (n z+N z-m) (min (g*m+f z*n z-d z*N z)
      (min (g*m+d z*N z-f z*n z) (f z*n z+d z*N z-g*m)))
    have h0n : n 0=m := by norm_num [n,d,k,rotC,rotS,g,hmv]
    have h0N : N 0=M := by norm_num [N,f,k,rotC,rotS,g,hMv]
    have h0k : k 0=0 := by norm_num [k,rotC,rotS]
    have H : ∀ᶠ z in 𝓝 0,0<min (A z) (B z) := by
      apply pos
      · dsimp [A,B,n,N,d,f,k,rotC,rotS]
        fun_prop (disch := positivity)
      · simp only [A,B,h0n,h0N,d,f,h0k,add_zero,sub_zero,lt_min_iff,g]
        have hM : 0<M := hm.trans hmM
        norm_num
        exact ⟨⟨hm,hM,hmM⟩,hM,by linarith only [htri],hM⟩
    filter_upwards [H] with z hz
    simp only [A,B,lt_min_iff] at hz
    exact ⟨by linarith only [hz.1.1.1],hz.1.1.2,hz.1.2.1,by linarith only [hz.1.2.2],
      by linarith only [hz.2.1],by linarith only [hz.2.2.1],by linarith only [hz.2.2.2.1],
      by linarith only [hz.2.2.2.2]⟩
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp small
  let z := min (ε/2) (1/2)
  have hz : 0<z := lt_min (by positivity) (by norm_num)
  have hzε : z<ε := (min_le_left ..).trans_lt (by linarith)
  have hz1 : z<1 := (min_le_right ..).trans_lt (by norm_num)
  have H := hball (y:=z) (by simpa [Real.dist_eq,abs_of_pos hz] using hzε)
  have hC : 0<rotC z := div_pos (by nlinarith only [mul_pos (sub_pos.mpr hz1) (show 0<1+z by linarith)])
    (by positivity)
  have hS : 0<rotS z := by dsimp [rotS]; positivity
  have hk : 0<k z := by dsimp [k]; positivity
  have hf : 0<f z := sub_pos.mpr H.1
  have hd : 0<d z := add_pos hg hk
  have hmul := rot_unit z
  have hsum : m+n z+N z=2*m+M := by
    dsimp only [n,N,d,f]
    rw [hmv,hMv]
    dsimp only [g]
    nlinarith only [congrArg (fun q : ℝ => q*x^2) hmul,congrArg (fun q : ℝ => q*v^2) hmul]
  have htriangle : N z/(f z*g)<m/(d z*f z)+n z/(d z*g) ∧
      n z/(d z*g)<m/(d z*f z)+N z/(f z*g) ∧
      m/(d z*f z)<n z/(d z*g)+N z/(f z*g) := by
    constructor
    · field_simp
      nlinarith only [H.2.2.2.2.2.1]
    constructor
    · field_simp
      nlinarith only [H.2.2.2.2.2.2.1]
    · field_simp
      nlinarith only [H.2.2.2.2.2.2.2]
  obtain ⟨p,q,r,hp,hq,hr,ht,hm₁,hm₂,hm₃⟩ := tilted_triangle_merit hk H.1 hm H.2.1
    H.2.2.1 H.2.2.2.1 H.2.2.2.2.1.le htriangle
  rw [hsum] at hm₁ hm₂ hm₃
  exact ⟨rotC z,rotS z,hmul,hm,H.2.1,H.2.2.1,p,q,r,hp,hq,hr,ht,hm₁,hm₂,hm₃⟩

end VolumePaper.PairEnd

