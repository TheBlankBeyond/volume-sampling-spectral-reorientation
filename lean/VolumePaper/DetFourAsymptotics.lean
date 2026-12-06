import VolumePaper.DetFourMean
import VolumePaper.BoundaryFull
import VolumePaper.FixedMatchedInfima
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.LiminfLimsup

namespace VolumePaper.DetFour
open VolumePaper.Model Filter
open scoped Topology

/-- The physical finite estimate at each admissible rank split. -/
def AnySplitBound : Prop :=
  ∀ {d k s : ℕ}, 0<d → 0<k → 1≤s → s≤d →
    ∀ U : RMat (d+k) d, Parseval U →
      samplingMean U ≤ (d:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ))

theorem basis_bound_any_split (H : AnySplitBound) {d k s : ℕ}
    (hd : 0<d) (hk : 0<k) (hs : 1≤s) (hsd : s≤d) :
    B (d+k) d ≤ (d:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)) := by
  unfold B
  apply csSup_le
  · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (by omega : d≤d+k)
    exact ⟨_,U,hU,rfl⟩
  · rintro _ ⟨U,hU,rfl⟩
    exact (basisCost_le_samplingMean U hU).trans (H hd hk hs hsd U hU)

theorem det_four_balanced (H : AnySplitBound) :
    ∀ d : ℕ, 1≤d → B (d+d) d ≤ (d:ℝ)^2/3+3*(d:ℝ)*Real.sqrt d := by
  intro d hd
  let s := Nat.sqrt d
  let D := (d:ℝ)
  let S := (s:ℝ)
  let R := Real.sqrt D
  have hs : 1≤s := by
    dsimp [s]
    exact Nat.le_sqrt.mpr (by simpa using hd)
  have hsd : s≤d := Nat.sqrt_le_self d
  have hD : 1≤D := by dsimp [D]; exact_mod_cast hd
  have hS : 1≤S := by dsimp [S]; exact_mod_cast hs
  have hSp : 0<S := by linarith
  have hR : 1≤R := by
    dsimp [R]
    simpa using Real.sqrt_le_sqrt hD
  have hR2 : R^2=D := Real.sq_sqrt (by linarith)
  have h1 : S^2≤D := by
    dsimp [S,s,D]
    exact_mod_cast Nat.sqrt_le' d
  have h2 : D<(S+1)^2 := by
    dsimp [D,S,s]
    rw [pow_two]
    exact_mod_cast Nat.lt_succ_sqrt d
  have hSR : S≤R := by
    by_contra! h
    nlinarith only [h1,hR2,mul_pos (sub_pos.mpr h) (show 0<S+R by linarith)]
  have hRS : R≤2*S := by
    have hRS' : R≤S+1 := by
      by_contra! h
      nlinarith only [h2,hR2,mul_pos (sub_pos.mpr h) (show 0<R+S+1 by linarith)]
    linarith
  have hquot : D/S≤2*R := (div_le_iff₀ hSp).2 (by
    nlinarith only [hR2,mul_nonneg (show 0≤R by linarith) (sub_nonneg.mpr hRS)])
  have h := basis_bound_any_split H (by omega : 0<d) (by omega : 0<d) hs hsd
  change B (d+d) d ≤ D/3*(D+S)*(1+2/S) at h
  have he : D/3*(D+S)*(1+2/S) = D^2/3+D/3*(S+2*(D/S)+2) := by
    field_simp [hSp.ne']
    <;> ring
  rw [he] at h
  have hcoef : S+2*(D/S)+2≤9*R := by linarith
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hcoef (show 0≤D/3 by positivity)])

theorem det_four_joint_upper (H : AnySplitBound) :
    ∀ ε>0, ∃ N : ℕ, ∀ d≥N, ∀ k≥N, C (d+k) k ≤ 1/3+ε := by
  intro ε hε
  obtain ⟨s,hs⟩ := exists_nat_gt (2/ε)
  have hs0 : (0:ℝ)<s := (div_pos (by norm_num) hε).trans hs
  have hs1 : 1≤s := by exact_mod_cast (show 0<s by exact_mod_cast hs0)
  refine ⟨s*s,?_⟩
  intro d hd k hk
  have hss : s≤s*s := Nat.le_mul_of_pos_right s (by omega)
  have hd' : 0<d := by omega
  have hk' : 0<k := by omega
  have hD : 0<(d:ℝ) := by exact_mod_cast hd'
  have hK : 0<(k:ℝ) := by exact_mod_cast hk'
  have hN : (s:ℝ)*(s:ℝ)≤k := by exact_mod_cast hk
  have hS1 : 1≤(s:ℝ) := by exact_mod_cast hs1
  have hb := basis_bound_any_split H hd' hk' hs1 (hss.trans hd)
  have hproj := (projector_boundary (k := k) (show 1≤k by omega) (by omega : k<d+k)).2
  rw [show d+k-k=d by omega] at hproj
  have hh : ((d:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)))/((d:ℝ)*(k+1)) =
      (1/3)*(((k:ℝ)+s)/(k+1))*(1+2/(s:ℝ)) := by field_simp [hD.ne']; <;> ring
  have haux : ((k:ℝ)+s)/(k+1)≤1+1/(s:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).2
    have hx : (s:ℝ)≤((k:ℝ)+1)/(s:ℝ) := (le_div_iff₀ hs0).2 (by nlinarith only [hN])
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith only [hx]
  have he : 2/(s:ℝ)<ε := (div_lt_iff₀ hs0).2 (by
    have hx := (div_lt_iff₀ hε).1 hs
    nlinarith only [hx])
  have hz : (1:ℝ)/3*(1+1/(s:ℝ))*(1+2/(s:ℝ))≤1/3+2/(s:ℝ) := by
    have HH : 2/(s:ℝ)^2≤2/(s:ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hs0
      nlinarith only [mul_nonneg hs0.le (sub_nonneg.mpr hS1)]
    field_simp [hs0.ne'] at HH ⊢
    nlinarith only [HH,hs0]
  have hden : 0≤(d:ℝ)*(k+1) := by positivity
  apply hproj.trans
  refine (div_le_div_of_nonneg_right hb hden).trans ?_
  rw [hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux (by norm_num))
    (by positivity)).trans (hz.trans (by linarith))

theorem det_four_beta_upper (H : AnySplitBound) {d : ℕ} (hd : 0<d) :
    VolumePaper.Design.beta d≤((d:ℝ)+2)/3 := by
  apply le_of_tendsto (VolumePaper.Design.scaled_basis_tendsto d)
  filter_upwards [eventually_ge_atTop (d+1)] with n hn
  let k := n-d
  have hk : 0<k := by dsimp [k]; omega
  have hnd : d+k=n := by dsimp [k]; omega
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have he : B (d+k) d ≤ (d:ℝ)/3*((k:ℝ)+d)*(1+2/(d:ℝ)) :=
    basis_bound_any_split H hd hk (by omega) le_rfl
  have hc : (k:ℝ)+d=n := by exact_mod_cast (by omega : k+d=n)
  rw [hnd,hc] at he
  apply (div_le_iff₀ hN).2
  exact he.trans_eq (by field_simp [hD.ne'] <;> ring)

private theorem C_nonneg (n k : ℕ) : 0≤C n k := by
  apply Real.sInf_nonneg
  rintro _ ⟨ev,he,rfl⟩
  unfold rho
  apply div_nonneg
  · unfold x
    apply Real.sSup_nonneg
    rintro _ ⟨O,hO,rfl⟩
    apply Real.sInf_nonneg
    rintro _ ⟨I,_,rfl⟩
    have hd : (Matrix.diagonal ev).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => (he i).le)
    have ho : (orientation ev O).PosSemidef := by
      simpa [orientation, Matrix.conjTranspose, Matrix.transpose] using
        hd.mul_mul_conjTranspose_same O
    exact ((ho.inv.submatrix (fun i : (Iᶜ : Finset (Fin n)) => i.val)).inv).trace_nonneg
  · unfold y elementary
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.prod_nonneg fun i _ => (he i).le)) (Finset.sum_nonneg fun _ _ =>
        Finset.prod_nonneg fun i _ => (he i).le)

theorem det_four_joint_limsup (H : AnySplitBound) (d k : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hk : Tendsto k atTop atTop) :
    Filter.limsup (fun j => C (d j+k j) (k j)) atTop ≤ 1/3 := by
  have hlow : atTop.IsCoboundedUnder (· ≤ ·) (fun j => C (d j+k j) (k j)) :=
    Filter.IsCoboundedUnder.of_frequently_ge (Frequently.of_forall
      (fun i => C_nonneg (d i+k i) (k i)))
  apply forall_gt_iff_le.mp
  intro z hz
  obtain ⟨a,ha,haz⟩ := exists_between hz
  obtain ⟨N,hN⟩ := det_four_joint_upper H (a-1/3) (by linarith)
  have hh : ∀ᶠ j in atTop, C (d j+k j) (k j) ≤ a := by
    filter_upwards [hd.eventually_ge_atTop N,hk.eventually_ge_atTop N] with j hj hj'
    have hx := hN (d j) hj (k j) hj'
    linarith
  exact (limsup_le_of_le hlow hh).trans_lt haz

end VolumePaper.DetFour
