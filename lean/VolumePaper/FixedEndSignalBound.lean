import VolumePaper.FixedEndSelectedDesign
import VolumePaper.FixedEndSupportGames

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- Under a direct ridge, multiplying the perturbed information weights
by c≤1 so that they lie below the original weights loses at most c in
the inverse-trace lower bound. -/
theorem signal_trace_scale {m r : ℕ} (D : Square r) (hd : D.PosDef) (W : RMat m r)
    (g h : Fin m → ℝ) (hg : ∀ i,0≤g i) (c : ℝ) (hc : 0<c) (h1 : c≤1)
    (hcomp : ∀ i,c*g i≤h i) :
    c*(D+Wᵀ*diagonal h*W)⁻¹.trace≤(D+Wᵀ*diagonal g*W)⁻¹.trace := by
  let M := D+Wᵀ*diagonal h*W
  let N := D+Wᵀ*diagonal g*W
  have orig : M.PosDef := hd.add_posSemidef ((posSemidef_diagonal_iff.mpr
    (fun i => (mul_nonneg hc.le (hg i)).trans (hcomp i))).conjTranspose_mul_mul_same W)
  have curr : N.PosDef := hd.add_posSemidef
    ((posSemidef_diagonal_iff.mpr hg).conjTranspose_mul_mul_same W)
  have gap : (M-c • N).PosSemidef := by
    have eq : M-c • N=(1-c) • D+Wᵀ*diagonal (fun i => h i-c*g i)*W := by
      have dg : diagonal (fun i => h i-c*g i)=diagonal h-c • diagonal g := by
        ext i j; by_cases e : i=j <;> simp [diagonal_apply,e]
      simp only [M,N,dg,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
        smul_add,sub_smul,one_smul]
      abel
    rw [eq]
    exact (hd.posSemidef.smul (sub_nonneg.mpr h1)).add
      ((posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hcomp i))).conjTranspose_mul_mul_same W)
  have tr := PairEnd.trace_inv_antitone M (c • N) orig (curr.smul hc) gap
  rw [inv_smul_real N hc.ne' curr.det_pos.ne',trace_smul,smul_eq_mul] at tr
  exact (le_inv_mul_iff₀ hc).mp tr

/-- Uniform support-level comparison from a smoothed Parseval law and the
cumulative pile-mass floor. -/
theorem signal_pile_precision {m k : ℕ} (p : Fin m → ℝ) (hp : ∀ i,0<p i)
    (D t b : ℝ) (hd : (m:ℝ)≤D) (ht : 0<t) (hb : 0≤b)
    (hfirst : D*t<1) (hsecond : D*b+(k:ℝ)*b/t<1)
    (load : Fin m → ℝ)
    (hload : ∀ i,(1-(m:ℝ)*b)*((1-(m:ℝ)*t)*p i+t)-b≤load i) :
    let c := (1-D*t)*(1-D*b-(k:ℝ)*b/t)
    0<c ∧ c≤1 ∧ ∀ i (h : ℕ), h≤k →
      0<load i-((h:ℝ)-1)*b ∧
      c*(p i*h/(load i-((h:ℝ)-1)*b))≤h := by
  let A := 1-D*t
  let B := 1-D*b-(k:ℝ)*b/t
  have D0 : 0≤D := (Nat.cast_nonneg m).trans hd
  have ap : 0<A := sub_pos.mpr hfirst
  have bp : 0<B := by dsimp [B]; linarith
  have k0 : 0≤(k:ℝ)*b/t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) ht.le
  have ale : A≤1 := by dsimp [A]; linarith [mul_nonneg D0 ht.le]
  have ble : B≤1 := by dsimp [B]; linarith [mul_nonneg D0 hb]
  refine ⟨mul_pos ap bp,(mul_le_mul_of_nonneg_right ale bp.le).trans (by simpa using ble),?_⟩
  intro i h hk
  let q := (1-(m:ℝ)*t)*p i+t
  have qa : A*p i≤(1-(m:ℝ)*t)*p i := mul_le_mul_of_nonneg_right
    (by dsimp [A]; linarith [mul_le_mul_of_nonneg_right hd ht.le]) (hp i).le
  have qt : t≤q := by dsimp [q]; linarith [mul_pos ap (hp i)]
  have qp : A*p i≤q := by dsimp [q]; linarith
  have pq := mul_le_mul_of_nonneg_left hd hb
  have floor : B*q≤load i-((h:ℝ)-1)*b := by
    have maxh : (h:ℝ)*b≤(k:ℝ)*b := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb
    have heavy := mul_le_mul_of_nonneg_left qt k0
    have eq : (k:ℝ)*b/t*t=(k:ℝ)*b := div_mul_cancel₀ _ ht.ne'
    rw [eq] at heavy
    have mass := hload i
    change (1-(m:ℝ)*b)*q-b≤_ at mass
    dsimp only [B]
    nlinarith only [heavy,maxh,mass,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hb) (ht.le.trans qt)]
  have den := (mul_pos bp (ht.trans_le qt)).trans_le floor
  refine ⟨den,?_⟩
  rw [←mul_div_assoc,div_le_iff₀ den]
  have left := (mul_le_mul_of_nonneg_left qp bp.le).trans floor
  nlinarith only [mul_le_mul_of_nonneg_left left (Nat.cast_nonneg (α:=ℝ) h)]

end
end VolumePaper.FixedEnd
