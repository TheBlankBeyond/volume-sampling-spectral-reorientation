import VolumePaper.PairEndPlanarClusters

namespace VolumePaper.PairEnd
open Finset Real
open scoped BigOperators
noncomputable section

def angularSlack (G : ℝ) (t θ : ι→ℝ) (i j : ι) : ℝ :=
  (t i)⁻¹+(t j)⁻¹-G*(1-cos (θ i-θ j))

/-- The exact row moment used to bootstrap the uniform leverage bound.
The checked equality retains both the first and second Fourier moments. -/
theorem angular_slack_row_moment {ι : Type*} [Fintype ι] (G : ℝ) (t θ : ι→ℝ)
    (tp : ∀i,0<t i) (C : ∑j,t j*cos (θ j)=0) (S : ∑j,t j*sin (θ j)=0) (i : ι) :
    let M := ∑j,(t j)^2
    let u := ∑j,(t j)^2*cos (θ i-θ j)
    let v := ∑j,(t j)^2*cos (2*(θ i-θ j))
    ∑j,(t j)^2*(1-cos (θ i-θ j))*angularSlack G t θ i j =
      (t i)⁻¹*(M-u)+(∑j,t j)-G*(3*M/2-2*u+v/2) := by
  let M := ∑j,(t j)^2
  let u := ∑j,(t j)^2*cos (θ i-θ j)
  let v := ∑j,(t j)^2*cos (2*(θ i-θ j))
  have cancel : ∑j,t j*cos (θ i-θ j)=0 := by
    simp_rw [cos_sub,mul_add,show ∀j : ι,t j*(cos (θ i)*cos (θ j))=cos (θ i)*(t j*cos (θ j)) by
      intro j; ring,show ∀j : ι,t j*(sin (θ i)*sin (θ j))=sin (θ i)*(t j*sin (θ j)) by intro j; ring]
    rw [sum_add_distrib,←mul_sum,←mul_sum,C,S]
    ring
  have row (j : ι) : (t j)^2*(1-cos (θ i-θ j))*angularSlack G t θ i j =
      (t i)⁻¹*((t j)^2-(t j)^2*cos (θ i-θ j))+
      (t j-t j*cos (θ i-θ j))-
      G*(3/2*(t j)^2-2*((t j)^2*cos (θ i-θ j))+(t j)^2*cos (2*(θ i-θ j))/2) := by
    rw [angularSlack,Real.cos_two_mul]
    field_simp [(tp j).ne']
    ring
  change _=(t i)⁻¹*(M-u)+(∑j,t j)-G*(3*M/2-2*u+v/2)
  simp_rw [row]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib,sum_sub_distrib,cancel,sub_zero]
  simp_rw [div_eq_mul_inv (_*_) (2:ℝ)]
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←sum_mul]
  dsimp [M,u,v]
  ring

/-- Solve the affine row identity in the reciprocal leverage. All
upper bounds may be independent rational enclosures. -/
theorem affine_row_leverage_bootstrap (a M u v G n Ω U V Z J K : ℝ)
    (uU : |u|≤U) (vV : |v|≤V) (J0 : 0≤J)
    (massCap : n≤M) (d : U<n)
    (Gcap : |G|≤2*J) (Glinear : |2*G-1|≤K)
    (e0 : 0≤(a⁻¹)*(M-u)+n-G*(3*M/2-2*u+v/2))
    (e1 : (a⁻¹)*(M-u)+n-G*(3*M/2-2*u+v/2)≤Ω)
    (EM : |(3*G/2-1)*M-n|≤Z) :
    |a⁻¹-1|≤(Ω+Z+K*U+J*V)/(n-U) := by
  let A := a⁻¹*(M-u)+n-G*(3*M/2-2*u+v/2)
  have Ap : 0≤A := e0
  have An : |A|≤Ω := (abs_of_nonneg Ap).trans_le e1
  have K0 : 0≤K := (abs_nonneg _).trans Glinear
  have up : u≤U := (le_abs_self _).trans uU
  have ul : n-U≤M-u := by linarith only [massCap,up]
  have dl : 0<n-U := sub_pos.mpr d
  have expr : (a⁻¹-1)*(M-u)=A+((3*G/2-1)*M-n)-(2*G-1)*u+G*v/2 := by
    dsimp [A]
    ring
  have terU := mul_le_mul Glinear uU (abs_nonneg u) K0
  have terV := mul_le_mul Gcap vV (abs_nonneg v) (by linarith only [J0] : 0≤2*J)
  have vcap : |G*v/2|≤J*V := by
    rw [abs_div,abs_mul,show |(2:ℝ)|=2 by norm_num]
    linarith only [terV]
  have h : |(a⁻¹-1)*(M-u)|≤Ω+Z+K*U+J*V := by
    rw [expr]
    have subT : |A+((3*G/2-1)*M-n)-(2*G-1)*u|≤
        |A+((3*G/2-1)*M-n)|+|(2*G-1)*u| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (A+((3*G/2-1)*M-n)) (-((2*G-1)*u))
    have raw := (abs_add_le (A+((3*G/2-1)*M-n)-(2*G-1)*u) (G*v/2)).trans
      (add_le_add (subT.trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    rw [abs_mul] at raw
    linarith only [raw,An,EM,terU,vcap]
  rw [abs_mul,abs_of_pos (dl.trans_le ul)] at h
  exact (le_div_iff₀ dl).mpr
    ((mul_le_mul_of_nonneg_left ul (abs_nonneg _)).trans h)

#print axioms angular_slack_row_moment
#print axioms affine_row_leverage_bootstrap
end
end VolumePaper.PairEnd
