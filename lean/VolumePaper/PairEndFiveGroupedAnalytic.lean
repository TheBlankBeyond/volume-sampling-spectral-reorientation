import VolumePaper.PairEndFiveGroupedAnalyticPhysical
import VolumePaper.PairEndFiveGroupedAnalyticCubic
import VolumePaper.PairEndDirectBoxGroups

namespace VolumePaper.PairEnd.FiveGroupedAnalytic
open Finset DirectCover VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- A Perron or angle box supplies the indicated absolute lower value on
the physical game. The integer witnesses are checked at the receiving box. -/
theorem pass_sound (B : FiveSpectral.Box) (angle : Bool) (k K : ℤ) (v : Fin 5→ℝ)
    (accepted : pass B angle k K=true) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (fit : FiveSpectral.fits B v) : realUnit K≤x v 2 := by
  let C := directBox B
  let p := point v
  let e := S+updiv (S+2*C.a1) 3
  change groupPass C angle k K=true at accepted
  unfold groupPass at accepted
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨dm,cc⟩,same⟩,arm⟩ := accepted
  have dm' : boxDomain C := by simpa only [domain,boxDomain,decide_eq_true_eq] using dm
  have ix : inside C p := from_fit fit
  have hf : feasible p := ⟨ord (by decide),ord (by decide),by change v 2+v 3≤1;linarith only [mass,vp 4]⟩
  have bp : 0<p.b := vp _
  have hp : 0<p.h := div_pos (vp _) (vp _)
  have head : p.b/p.h=v 0 := by change v 1/(v 1/v 0)=v 0;field_simp [(vp 0).ne',(vp 1).ne']
  obtain ⟨Y,z,sum,yr,zlow,zup,zc,sym,det⟩ := physical_group_merits v vp ord mass
  have kz := root_bound C p ix dm' k Y z sum yr zlow zc cc
  have kp : 0≤realUnit k := fixed_lower_nil (of_decide_eq_true cc).1
  have miss := realUnit_mono same
  rw [realUnit_add] at miss
  have mx : realUnit K≤p.b+v 4 := by
    apply miss.trans
    apply add_le_add (enclosed_real ix.1).1
    have q := box_missing_mass C p ix hf
    change realUnit (max 0 (S-C.a1-C.j1))≤1-v 2-v 3 at q
    linarith only [q,mass]
  cases angle
  · change decide (K≤S+md (max 0 (C.b0-C.a1)) (rd (S+k) (C.b0+S+k)))=true at arm
    have s := of_decide_eq_true arm
    have m := symmetric_box_merit C p dm' ix hf k 0 (1+z) kp (by simp) (by simp) (by linarith)
    apply (le_min mx _).trans sym
    apply (realUnit_mono s).trans
    simpa [rd,add_assoc] using m
  · change (decide (mu C.h1 (max 0 (e+2*C.a1-C.b0))≤C.b0) && detEnd C 0 (S+k) K && detEnd C 0 e K)=true at arm
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at arm
    obtain ⟨⟨guard,low⟩,high⟩ := arm
    have upper := rounded_divisor_upper (S+2*C.a1) (y:=3) (by decide)
    simp at upper
    have eh : 1+z≤realUnit e := by
      rw [show realUnit e=1+realUnit (updiv (S+2*C.a1) 3) by simp [e]]
      change z≤(1+2*p.a)/3 at zup
      linarith only [upper,zup,(enclosed_real ix.2.2.1).2]
    have el : realUnit (S+k)≤1+z := by simp;linarith only [kz]
    have gg : realUnit 0≤realUnit (S+k) := by simp;linarith only [kp]
    have trueguard : 1+z≤p.b/p.h+p.b-2*p.a := by
      have H := (rounded_product_upper C.h1 (max 0 (e+2*C.a1-C.b0))).trans (realUnit_mono guard)
      simp at H
      have U := (enclosed_real ix.2.1).2
      have A := (enclosed_real ix.2.2.1).2
      have b := (enclosed_real ix.1).1
      have t : 1+z+2*p.a-p.b≤max 0 (realUnit e+2*realUnit C.a1-realUnit C.b0) :=
        (by linarith only [eh,A,b] : 1+z+2*p.a-p.b≤realUnit e+2*realUnit C.a1-realUnit C.b0).trans (le_max_right _ _)
      have m := (mul_le_mul_of_nonneg_left t hp.le).trans
        ((mul_le_mul_of_nonneg_right U (le_max_left _ _)).trans (H.trans b))
      have q : 1+z+2*p.a-p.b≤p.b/p.h := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using m)
      linarith only [q]
    rw [head] at trueguard
    apply (le_min mx _).trans (det trueguard)
    have result := determinant_endpoint_interpolation p.b p.h p.a (realUnit 0) (realUnit (S+k)) (realUnit e)
      (1+z) (realUnit K) bp hp.le (by simp) gg el eh (det_endpoint_signed C p dm' ix hf hp.le 0 (S+k) K (by simp) gg low)
      (det_endpoint_signed C p dm' ix hf hp.le 0 e K (by simp) (gg.trans (el.trans eh)) high)
    simpa only [realUnit_zero] using result

end
end VolumePaper.PairEnd.FiveGroupedAnalytic
