import VolumePaper.MultiEndWishartGeometricMass

namespace VolumePaper.MultiEnd
open Finset Filter Real
open scoped BigOperators Topology

noncomputable def geometricProfileExponent (θ g ε A B L s p : ℝ) : ℝ :=
  -(θ*(B-A-L*ε))*((1-L*s/(1-B))/(1+s*ε-A))*
       (((2-g*ε)-(2+g*L)*exp (-(g*L)))/g)+
    (B-A)*(2*p*(p+ε)/(1-B-2*p*ε))

/-- Exact normalization at the square-root scale. All left-hand
parameters except the dimension and geometric rate are unscaled. -/
theorem geometric_profile_normal_form {x A B L s p g θ : ℝ} (xp : 0<x) (gp : 0<g) :
    let R := x^2
    let q := 1-g/x
    let δ := L*s/(R-B);
    -(θ*x)*(B-L-A)*((1-δ)/(R+s-A))*
       (((1+q)-(2+(1-q)*L)*exp (-((1-q)*L)))/(1-q))+
       (B-A)*(2*p*(p+1)/(R-B-2*p))=
      R*geometricProfileExponent θ g (1/x) (A/R) (B/R) (L/x) (s/x) (p/x) := by
  dsimp only [geometricProfileExponent]
  have eq : 1-(1-g/x)=g/x := by ring
  rw [eq]
  have a : 1-B/x^2=(x^2-B)/x^2 := by field_simp
  have b : 1+s/x*(1/x)-A/x^2=(x^2+s-A)/x^2 := by field_simp
  have c : 1-B/x^2-2*(p/x)*(1/x)=(x^2-B-2*p)/x^2 := by field_simp
  rw [c,b,a,show -(g/x*L)=-(g*(L/x)) by ring]
  simp only [div_div_eq_mul_div]
  field_simp <;> ring

theorem geometric_profile_limit {θ g K α β : ℝ} (gp : 0<g) (ab : α<1) (bb : β<1)
    {ε A B L s p : ℕ→ℝ} (he : Tendsto ε atTop (𝓝 0)) (ha : Tendsto A atTop (𝓝 α))
    (hb : Tendsto B atTop (𝓝 β)) (hl : Tendsto L atTop (𝓝 K)) (hs : Tendsto s atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 (θ/((1-β)*g^2)))) :
    Tendsto (fun n=>geometricProfileExponent θ g (ε n) (A n) (B n) (L n) (s n) (p n)) atTop
      (𝓝 (-(θ*(β-α))*(((2-(2+g*K)*exp (-(g*K)))/g)/(1-α))+
          (β-α)*(2*θ^2/((1-β)^3*g^4)))) := by
  have d : (1:ℝ)-β≠0 := (sub_pos.mpr bb).ne'
  have a : (1:ℝ)-α≠0 := (sub_pos.mpr ab).ne'
  have ct (c : ℝ) : Tendsto (fun _ : ℕ=>c) atTop (𝓝 c) := tendsto_const_nhds
  have hd := (ct 1).sub hb
  have h1 := (ct 1).sub ((hl.mul hs).div hd d)
  have h2 := ((ct 1).add (hs.mul he)).sub ha
  have h3 := ((ct 2).sub ((ct g).mul he)).sub
    (((ct 2).add ((ct g).mul hl)).mul (Real.continuous_exp.continuousAt.tendsto.comp (((ct g).mul hl).neg)))
  unfold geometricProfileExponent
  convert ((((((ct θ).mul (((hb.sub ha).sub (hl.mul he)))).neg).mul
    (h1.div h2 (by simpa using a))).mul (h3.div_const g)).add
    ((hb.sub ha).mul ((((ct 2).mul hp).mul (hp.add he)).div
      (hd.sub (((ct 2).mul hp).mul he)) (by simpa using d)))) using 1
  simp only [mul_zero,sub_zero,zero_div,add_zero]
  field_simp <;> ring

#print axioms geometric_profile_normal_form
#print axioms geometric_profile_limit
end VolumePaper.MultiEnd

