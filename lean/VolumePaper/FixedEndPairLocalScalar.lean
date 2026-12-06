import VolumePaper.PairEndOccupancy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

namespace VolumePaper.FixedEnd.PairLocal

/-- Equal-cost equation on the three-row inverse head core, after division
by the positive quantities h and v. The perturbation is e=u*c/v. -/
def crossEquation (r v e d : ℝ) : ℝ :=
  (1-d)*(d+e)-(1-v-d)*(r*(1-d)+2*d)

private theorem equation_bracket {r v e : ℝ} (rl : 99/100≤r) (rh : r≤101/100)
    (vl : 49/100≤v) (vh : v≤51/100) (el : 0≤e) (eh : e≤1/25) :
    crossEquation r v e (1/4)<0 ∧ 0<crossEquation r v e (5/12) := by
  constructor
  · have low := mul_le_mul (show (24/100:ℝ)≤1-v-1/4 by linarith)
        (show (99/100:ℝ)*(1-1/4)+2*(1/4)≤r*(1-1/4)+2*(1/4) by linarith)
        (by norm_num) (by linarith : 0≤1-v-1/4)
    unfold crossEquation
    linarith
  · have up := mul_le_mul (show 1-v-5/12≤(1-49/100-5/12:ℝ) by linarith)
        (show r*(1-5/12)+2*(5/12)≤(101/100:ℝ)*(1-5/12)+2*(5/12) by linarith)
        (by linarith) (by norm_num)
    unfold crossEquation
    linarith

private theorem equation_slope {r v e d z : ℝ} (rl : 99/100≤r) (rh : r≤101/100)
    (vl : 49/100≤v) (eh : e≤1/25)
    (dl : 1/4≤d) (dh : d≤5/12) (zl : 1/4≤z) (zh : z≤5/12) :
    ∃ m : ℝ,1≤m ∧ crossEquation r v e d-crossEquation r v e z=m*(d-z) := by
  let m := 1+r-(1-v)*(2-r)+(1-r)*(d+z)-e
  refine ⟨m,?_,by dsimp [m,crossEquation]; ring⟩
  have p := mul_le_mul (show 1-v≤(51/100:ℝ) by linarith) (show 2-r≤(101/100:ℝ) by linarith)
    (show 0≤2-r by linarith) (by norm_num)
  have q := mul_nonneg (show 0≤1-r+(1/100:ℝ) by linarith) (show 0≤d+z by linarith)
  dsimp [m]
  linarith

private theorem equation_root {r v e : ℝ} (rl : 99/100≤r) (rh : r≤101/100)
    (vl : 49/100≤v) (vh : v≤51/100) (el : 0≤e) (eh : e≤1/25) :
    ∃ d∈Set.Icc (1/4:ℝ) (5/12),crossEquation r v e d=0 := by
  have b := equation_bracket rl rh vl vh el eh
  have cont : Continuous (crossEquation r v e) := by unfold crossEquation; fun_prop
  exact intermediate_value_Icc (by norm_num) cont.continuousOn ⟨b.1.le,b.2.le⟩

private theorem reference {h P : ℝ} (hl : 332/1000≤h) (hh : h≤334/1000)
    (pl : 332/1000≤P) (ph : P≤334/1000) (sum : P+2*h=1) :
    let x := PairEnd.occupancyRoot h P
    let z := P/(x+2*P)
    z∈Set.Icc (1/4:ℝ) (5/12) ∧ crossEquation (P/h) (1/2) 0 z=0 ∧
      1-h-(P-h)*z=(1+x)/2 := by
  let x := PairEnd.occupancyRoot h P
  have hpos : 0<h := by linarith
  have ppos : 0<P := by linarith
  have spec := PairEnd.occupancy_spec hpos ppos
  change 0<x ∧ _ at spec
  have eq : x^2+P*x-2*h*P=0 := (VolumeOccupancy.root_quadratic _ _ _ hpos ppos spec.1).mp spec.2
  have lo : 28/100<x := by
    by_contra! small
    have a := mul_self_le_mul_self spec.1.le small
    have b := mul_le_mul ph small spec.1.le (by norm_num)
    have c := mul_le_mul hl pl (by norm_num) hpos.le
    nlinarith only [a,b,c,eq]
  have hi : x<38/100 := by
    by_contra! large
    have a := mul_self_le_mul_self (by norm_num : (0:ℝ)≤38/100) large
    have b := mul_le_mul pl large (by norm_num) ppos.le
    have c := mul_le_mul hh ph ppos.le (by norm_num)
    nlinarith only [a,b,c,eq]
  let z := P/(x+2*P)
  have den : 0<x+2*P := by linarith
  have mz : z*(x+2*P)=P := div_mul_cancel₀ _ den.ne'
  have Z : z∈Set.Icc (1/4:ℝ) (5/12) :=
    ⟨(le_div_iff₀ den).mpr (by linarith),(div_le_iff₀ den).mpr (by linarith)⟩
  change z∈_ ∧ _ ∧ _
  refine ⟨Z,?_,?_⟩
  · change crossEquation (P/h) (1/2) 0 z=0
    calc
      _ = -P*(x^2+P*x-2*h*P)/(2*h*(x+2*P)^2) := by
        dsimp [crossEquation,z]
        field_simp [hpos.ne',den.ne']
        ring
      _ = 0 := by rw [eq]; simp
  · change 1-h-(P-h)*z=(1+x)/2
    dsimp only [z]
    field_simp [den.ne']
    nlinarith only [eq,congrArg (fun t : ℝ => t*x) sum,congrArg (fun t : ℝ => t*P) sum]

/-- A uniform root-location estimate, yielding d→1/3 whenever the
normalized parameters tend to (1,1/2,0). -/
theorem local_root_distance {r v e d : ℝ} (rl : 99/100≤r) (rh : r≤101/100)
    (vl : 49/100≤v) (eh : e≤1/25) (D : d∈Set.Icc (1/4:ℝ) (5/12))
    (root : crossEquation r v e d=0) :
    |d-1/3|≤|crossEquation r v e (1/3)| := by
  obtain ⟨m,m1,eq⟩ := equation_slope rl rh vl eh D.1 D.2 (by norm_num : (1/4:ℝ)≤1/3) (by norm_num)
  have h := congrArg abs eq
  rw [root,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by linarith : 0≤m)] at h
  rw [h]
  exact le_mul_of_one_le_left (abs_nonneg _) m1

/-- The equalizer persists uniformly near the balanced two-atom limit.
Assign the larger head to the antisymmetric row direction when P≥h, and
the smaller head when P≤h. The loss is at most three times the small
third eigenweight, with a constant independent of the occupancy. -/
theorem local_inverse_equalizer {h P u v c : ℝ}
    (hl : 332/1000≤h) (hh : h≤334/1000) (pl : 332/1000≤P) (ph : P≤334/1000)
    (psum : P+2*h=1) (vl : 49/100≤v) (vh : v≤51/100)
    (cl : 0≤c) (ch : c≤1/100) (hs : u+v+c=1)
    (order : (P≥h → u≤v) ∧ (P<h → v≤u)) :
    ∃ d∈Set.Icc (1/4:ℝ) (5/12),c<d ∧ d<u ∧
      |d-1/3|≤|crossEquation (P/h) v (u*c/v) (1/3)| ∧
      h*(1-d)*(u*c+v*d)=v*(u+c-d)*(P*(1-d)+2*h*d) ∧
      (1+PairEnd.occupancyRoot h P)/2-3*c ≤ 1-h-(P-h)*d := by
  let r := P/h
  let e := u*c/v
  have hpos : 0<h := by linarith
  have vpos : 0<v := by linarith
  have upos : 0<u := by linarith
  have rl : 99/100≤r := (le_div_iff₀ hpos).mpr (by linarith)
  have rh : r≤101/100 := (div_le_iff₀ hpos).mpr (by linarith)
  have el : 0≤e := div_nonneg (mul_nonneg upos.le cl) vpos.le
  have ecl : e≤2*c := (div_le_iff₀ vpos).mpr (by nlinarith only [mul_nonneg (show 0≤2*v-u by linarith) cl])
  have eh : e≤1/25 := by linarith
  let x := PairEnd.occupancyRoot h P
  let z := P/(x+2*P)
  obtain ⟨Z,F,Zeq⟩ := reference hl hh pl ph psum
  change z∈_ at Z
  change crossEquation r (1/2) 0 z=0 at F
  change 1-h-(P-h)*z=(1+x)/2 at Zeq
  obtain ⟨d,D,eqD⟩ := equation_root rl rh vl vh el eh
  have dlow : c<d := by linarith only [D.1,ch]
  have dhigh : d<u := by linarith only [D.2,hs,ch,vh]
  refine ⟨d,D,dlow,dhigh,local_root_distance rl rh vl eh D eqD,?_,?_⟩
  · dsimp [crossEquation,r,e] at eqD
    field_simp [vpos.ne',hpos.ne'] at eqD
    rw [show u+c-d=1-v-d by linarith]
    linear_combination eqD
  let B := r*(1-z)+2*z
  have RZ : z≤1 := by linarith only [Z.2]
  have Z0 : 0≤z := by linarith only [Z.1]
  have B0 : 0≤B := add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have B3 : B≤3 := by
    have k := mul_le_mul rh (show 1-z≤1 by linarith) (show 0≤1-z by linarith) (by norm_num)
    dsimp [B]
    linarith only [k,Z.2]
  have eqZ : crossEquation r v e z=(v-1/2)*B+(1-z)*e := by
    dsimp [B]
    dsimp [crossEquation] at F ⊢
    linear_combination F
  obtain ⟨m,hm,M⟩ := equation_slope rl rh vl eh D.1 D.2 Z.1 Z.2
  rw [eqD,eqZ] at M
  change (1+x)/2-3*c≤_
  rw [←Zeq]
  by_cases orderP : h≤P
  · have vlow : -c/2≤v-1/2 := by linarith only [hs,order.1 orderP]
    have F0 : -(3*c)/2≤(v-1/2)*B+(1-z)*e := by
      have pos := mul_nonneg (show 0≤v-1/2+c/2 by linarith) B0
      have small := mul_nonneg cl (show 0≤3-B by linarith)
      nlinarith only [pos,small,mul_nonneg (sub_nonneg.mpr RZ) el]
    have intercept : d-z≤3*c := by
      by_contra! G
      nlinarith only [G,cl,M,F0,mul_nonneg (sub_nonneg.mpr hm) (show 0≤d-z by linarith)]
    have g := mul_nonneg (sub_nonneg.mpr orderP) (show 0≤3*c-(d-z) by linarith)
    have s := mul_nonneg cl (show 0≤1-(P-h) by linarith)
    nlinarith only [g,s]
  · have less := lt_of_not_ge orderP
    have vhigh : v≤1/2 := by linarith only [hs,order.2 less,cl]
    have F1 : (v-1/2)*B+(1-z)*e≤2*c := by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr vhigh) B0,mul_nonneg Z0 el,ecl]
    have intercept : z-d≤3*c := by
      by_contra! G
      nlinarith only [G,M,F1,cl,mul_nonneg (sub_nonneg.mpr hm) (show 0≤z-d by linarith)]
    have g := mul_nonneg (sub_nonneg.mpr less.le) (show 0≤3*c-(z-d) by linarith)
    have s := mul_nonneg cl (show 0≤1-(h-P) by linarith)
    nlinarith only [g,s]

end VolumePaper.FixedEnd.PairLocal

