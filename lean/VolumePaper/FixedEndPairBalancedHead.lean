import VolumePaper.FixedEndPairLocalScale
import VolumePaper.FixedEndPairBalancedNoise
import Mathlib.Tactic.FunProp

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail
open scoped Topology BigOperators
noncomputable section

structure HeadChoice where
  Q : Square 3
  d : ℝ
  V : ℝ

namespace HeadChoice
variable {k : ℕ} {w : Fin (k+2)→ℝ}
def K (H : HeadChoice) (L : BalancedLayout w) := orientation (fun i => w (L.axes (.inl i))) H.Q
def Valid (H : HeadChoice) (L : BalancedLayout w) : Prop :=
  Orthogonal H.Q ∧ H.d∈Set.Icc (1/4:ℝ) (5/12) ∧
    |H.d-1/3|≤|crossEquation (L.P/L.h) (L.v/L.s) ((L.u/L.s)*(L.c/L.s)/(L.v/L.s)) (1/3)| ∧
    0<H.V ∧ (∀i,H.K L i i=L.s*(if i=0 then H.d else (1-H.d)/2)) ∧
    (∀ i j,i≠j → twoMinor (H.K L) i j =
      if i=0 ∨ j=0 then (L.u*L.c+L.v*(L.s*H.d))/2 else L.v*(L.u+L.c-L.s*H.d)) ∧
    (∀ i j,i≠j → 0<twoMinor (H.K L) i j ∧ L.p i*H.K L j j+L.p j*H.K L i i=H.V*twoMinor (H.K L) i j) ∧
    L.s*L.θ-3*L.c≤L.e0*H.V
end HeadChoice

variable {k : ℕ→ℕ} {w : ∀ j,Fin (k j+2)→ℝ}

theorem head_layout_limits (L : ∀ j,BalancedLayout (w j)) (wp : ∀ j i,0≤w j i)
    (norm : ∀ j,∑i,w j i=1) (ul : Tendsto (fun j => (L j).u) atTop (𝓝 (1/2)))
    (vl : Tendsto (fun j => (L j).v) atTop (𝓝 (1/2))) :
    Tendsto (fun j => (L j).c) atTop (𝓝 0) ∧ Tendsto (fun j => (L j).s) atTop (𝓝 1) ∧
      Tendsto (fun j => (L j).t) atTop (𝓝 0) := by
  have upper j : (L j).c≤1-(L j).u-(L j).v := by
    have tt : 0≤(L j).t := by rw [←(L j).total_piles (norm j)]
                              exact sum_nonneg (fun g _ => sum_nonneg (fun i _ => wp _ _))
    change 0≤1-((L j).u+(L j).v+(L j).c) at tt
    linarith
  have cl := squeeze_zero (fun j => wp j ((L j).axes (.inl 2))) upper
    (by convert ((tendsto_const_nhds (x:=(1:ℝ))).sub ul).sub vl using 1 <;> norm_num)
  change Tendsto (fun j => (L j).c) atTop (𝓝 0) at cl
  have sl : Tendsto (fun j => (L j).s) atTop (𝓝 1) := by
    convert (ul.add vl).add cl using 1 <;> norm_num
  refine ⟨cl,sl,?_⟩
  simpa only [BalancedLayout.t,sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub sl

theorem balanced_elementary_limit (L : ∀j,BalancedLayout (w j)) (wp : ∀j i,0≤w j i)
    (norm : ∀j,∑i,w j i=1) (ul : Tendsto (fun j => (L j).u) atTop (𝓝 (1/2)))
    (vl : Tendsto (fun j => (L j).v) atTop (𝓝 (1/2))) :
    Tendsto (fun j => elementary (w j) 2) atTop (𝓝 (1/4)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun j => (L j).u*(L j).v) (h:=fun j => (1-(L j).u^2-(L j).v^2)/2)
  · convert ul.mul vl using 1 <;> norm_num
  · convert (((tendsto_const_nhds (x:=(1:ℝ))).sub (ul.pow 2)).sub (vl.pow 2)).div_const 2 using 1 <;> norm_num
  · intro j
    let A := L j
    have t0 : 0≤A.t := by rw [←A.total_piles (norm j)]; exact sum_nonneg (fun g _ => A.pile_nonnegative (wp j) g)
    have u0 : 0≤A.u := wp _ _
    have v0 : 0≤A.v := wp _ _
    have c0 : 0≤A.c := wp _ _
    have s0 : 0≤A.s := by change 0≤A.u+A.v+A.c; linarith
    have R := A.reserve_elementary (wp j) (norm j)
    change A.u*A.v≤_
    dsimp only [BalancedLayout.e0] at R
    linarith only [R,mul_nonneg u0 c0,mul_nonneg v0 c0,mul_nonneg s0 t0]
  · intro j
    let A := L j
    let a := A.axes (.inl 0)
    let b := A.axes (.inl 1)
    have ab : a≠b := fun h => (show (0:Fin 3)≠1 by decide) (Sum.inl.inj (A.axes.injective h))
    have sqs : A.u^2+A.v^2≤∑i,(w j i)^2 := by
      change (w j a)^2+(w j b)^2≤_
      rw [←Finset.sum_pair ab (f:=fun i => (w j i)^2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
    have H := PairEnd.esp_two_moment (w j) univ
    change 2*elementary (w j) 2=(∑i,w j i)^2-∑i,(w j i)^2 at H
    rw [norm j] at H
    change _≤(1-A.u^2-A.v^2)/2
    linarith only [H,sqs]

theorem balanced_theta_limit (L : ∀j,BalancedLayout (w j))
    (h : Tendsto (fun j => (L j).h) atTop (𝓝 (1/3))) (p : Tendsto (fun j => (L j).P) atTop (𝓝 (1/3))) :
    Tendsto (fun j => (L j).θ) atTop (𝓝 (2/3)) := by
  have f : Continuous (fun x : ℝ×ℝ => (1+PairEnd.occupancyRoot x.1 x.2)/2) := by
    unfold PairEnd.occupancyRoot
    fun_prop
  have z : (1+PairEnd.occupancyRoot (1/3) (1/3))/2=2/3 := by norm_num [PairEnd.occupancyRoot]
  have val := f.tendsto ((1/3,1/3):ℝ×ℝ) |>.comp (h.prodMk_nhds p)
  change Tendsto (fun j => (L j).θ) atTop (𝓝 ((1+PairEnd.occupancyRoot (1/3) (1/3))/2)) at val
  rwa [z] at val

theorem balanced_head_sequence (L : ∀j,BalancedLayout (w j)) (wp : ∀j i,0<w j i)
    (norm : ∀j,∑i,w j i=1) (hl : Tendsto (fun j => (L j).h) atTop (𝓝 (1/3)))
    (pl : Tendsto (fun j => (L j).P) atTop (𝓝 (1/3))) (ul : Tendsto (fun j => (L j).u) atTop (𝓝 (1/2)))
    (vl : Tendsto (fun j => (L j).v) atTop (𝓝 (1/2))) :
    ∃ H : ℕ→HeadChoice,(∀ᶠ j in atTop,(H j).Valid (L j)) ∧
      (∀g,Tendsto (fun j => (H j).K (L j) g g) atTop (𝓝 (1/3))) ∧
      ∀g l,g≠l → Tendsto (fun j => twoMinor ((H j).K (L j)) g l) atTop (𝓝 (1/12)) := by
  obtain ⟨cl,sl,_⟩ := head_layout_limits L (fun j i => (wp j i).le) norm ul vl
  have vc := vl.div sl (by norm_num)
  have cs := cl.div sl (by norm_num)
  have ex : ∀ᶠ j in atTop,∃ H : HeadChoice,H.Valid (L j) := by
    filter_upwards [hl.eventually_const_lt (by norm_num : (332/1000:ℝ)<1/3),
      hl.eventually_lt_const (by norm_num : (1/3:ℝ)<334/1000),
      pl.eventually_const_lt (by norm_num : (332/1000:ℝ)<1/3),pl.eventually_lt_const (by norm_num : (1/3:ℝ)<334/1000),
      vc.eventually_const_lt (by norm_num : (49/100:ℝ)<(1/2)/1),vc.eventually_lt_const (by norm_num : ((1/2)/1:ℝ)<51/100),
      cs.eventually_lt_const (by norm_num : (0/1:ℝ)<1/100),sl.eventually_const_lt zero_lt_one] with j h0 h1 p0 p1 v0 v1 c1 s0
    let A := L j
    obtain ⟨Q,g,V,ho,D,dd,Vp,diag,minor,cost,merit⟩ := inverse_head_core s0 (rfl : A.u+A.v+A.c=A.s)
      h0.le h1.le p0.le p1.le A.psum v0.le v1.le (wp j (A.axes (.inl 2))).le c1.le A.order
    refine ⟨⟨Q,g,V⟩,?_⟩
    change Orthogonal Q ∧ _
    simpa only [HeadChoice.Valid,HeadChoice.K,A.signal_labels] using And.intro ho ⟨D,dd,Vp,diag,minor,cost,merit⟩
  classical
  let H j := if eh : ∃ X : HeadChoice,X.Valid (L j) then eh.choose else ⟨0,0,0⟩
  have ok : ∀ᶠ j in atTop,(H j).Valid (L j) := ex.mono (fun j e => by simp only [H,dif_pos e]; exact e.choose_spec)
  have testL : Tendsto (fun j => crossEquation ((L j).P/(L j).h) ((L j).v/(L j).s)
      (((L j).u/(L j).s)*((L j).c/(L j).s)/((L j).v/(L j).s)) (1/3)) atTop (𝓝 0) := by
    have rr := pl.div hl (by norm_num)
    have uu := ul.div sl (by norm_num)
    have ee := (uu.mul cs).div vc (by norm_num)
    unfold crossEquation
    convert ((tendsto_const_nhds (x:=(1-1/3:ℝ))).mul ((tendsto_const_nhds (x:=(1/3:ℝ))).add ee)).sub
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub vc).sub (tendsto_const_nhds (x:=(1/3:ℝ)))).mul
        ((rr.mul (tendsto_const_nhds (x:=(1-1/3:ℝ)))).add (tendsto_const_nhds (x:=(2*(1/3):ℝ))))) using 1 <;> norm_num
  have dL : Tendsto (fun j => (H j).d) atTop (𝓝 (1/3)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε εp
    filter_upwards [ok,testL.abs.eventually_lt_const (by simpa using εp)] with j good bound
    rw [Real.dist_eq]
    exact good.2.2.1.trans_lt bound
  refine ⟨H,ok,fun g => ?_,fun g l ne => ?_⟩
  · have e := ok.mono (fun j h => h.2.2.2.2.1 g)
    refine Tendsto.congr' (e.mono (fun j h => h.symm)) ?_
    by_cases z : g=0
    · simp only [if_pos z]
      simpa only [one_mul] using sl.mul dL
    · simp only [if_neg z]
      convert sl.mul (((tendsto_const_nhds (x:=(1:ℝ))).sub dL).div_const 2) using 1 <;> norm_num
  · have e := ok.mono (fun j h => h.2.2.2.2.2.1 g l ne)
    refine Tendsto.congr' (e.mono (fun j h => h.symm)) ?_
    by_cases z : g=0 ∨ l=0
    · simp only [if_pos z]
      convert ((ul.mul cl).add (vl.mul (sl.mul dL))).div_const 2 using 1 <;> norm_num
    · simp only [if_neg z]
      convert vl.mul ((ul.add cl).sub (sl.mul dL)) using 1 <;> norm_num

end
end VolumePaper.FixedEnd.PairLocal

