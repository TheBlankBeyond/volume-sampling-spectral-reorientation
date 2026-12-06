import VolumePaper.PairEndPlanarCollapse

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators Classical
noncomputable section

def crossAfter (i : Fin 3) : Fin 3 := i+1
def crossBefore (i : Fin 3) : Fin 3 := i+2

private theorem three_cross_different (i : Fin 3) :
    crossAfter i≠crossBefore i ∧ crossAfter i≠i ∧ crossBefore i≠i := by
  fin_cases i <;> decide

theorem sum_cross_triple (f : Fin 3→ℝ) (i : Fin 3) :
    (∑j,f j)=f (crossAfter i)+f (crossBefore i)+f i := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp only [crossAfter,crossBefore] <;>
    first
    | change f 0+f 1+f 2=f 1+f 2+f 0; ring
    | change f 0+f 1+f 2=f 2+f 0+f 1; ring
    | change f 0+f 1+f 2=f 0+f 1+f 2; ring

theorem asymptotic_planar_distortion (α X Y : Fin 3→ℝ) (δ L : ℝ)
    (norm : ∑i,α i=1) (aband : ∀i,1/4≤α i ∧ α i≤2/5)
    (cx : ∑i,α i*X i=0) (cy : ∑i,α i*Y i=0)
    (δ0 : 0≤δ) (δcap : δ≤1/10000) (Lp : 0≤L)
    (deficit : ∀i,0≤1-(X i^2+Y i^2) ∧ 1-(X i^2+Y i^2)≤δ*L ∧ 1-(X i^2+Y i^2)≤δ^2)
    (i : Fin 3)
    (D0 : 1≤1-(X (crossAfter i)*X (crossBefore i)+Y (crossAfter i)*Y (crossBefore i))) :
    let g := crossAfter i
    let h := crossBefore i
    let D := 1-(X g*X h+Y g*Y h)
    collapseDen α g h i-D≤4*δ*L ∧ 1/2≤collapseDen α g h i := by
  let g := crossAfter i
  let h := crossBefore i
  let D := 1-(X g*X h+Y g*Y h)
  let e := fun j => 1-(X j^2+Y j^2)
  have ap j : 0<α j := by linarith only [(aband j).1]
  have a3 : α g+α h+α i=1 := (sum_cross_triple α i).symm.trans norm
  have x3 : α g*X g+α h*X h+α i*X i=0 := (sum_cross_triple _ i).symm.trans cx
  have y3 : α g*Y g+α h*Y h+α i*Y i=0 := (sum_cross_triple _ i).symm.trans cy
  have E : collapseDen α g h i-D=(α g^2*e g+α h^2*e h-α i^2*e i)/(2*α g*α h) :=
    centered_vector_distortion _ _ _ _ _ _ _ _ _ (ap g) (ap h) a3 x3 y3
  have dP : 0<2*α g*α h := mul_pos (mul_pos (by norm_num) (ap g)) (ap h)
  have Dp : 1≤D := D0
  have lowDen : 1/8≤2*α g*α h := by
    nlinarith only [mul_le_mul (aband g).1 (aband h).1 (by norm_num : (0:ℝ)≤1/4) (ap g).le]
  have mult j : (α j)^2≤4/25 := by
    nlinarith only [pow_le_pow_left₀ (ap j).le (aband j).2 2]
  have d0 j : 0≤e j := (deficit j).1
  change collapseDen α g h i-D≤4*δ*L ∧ 1/2≤collapseDen α g h i
  constructor
  · rw [E,div_le_iff₀ dP]
    have E₁ := mul_le_mul (mult g) (deficit g).2.1 (d0 g) (by norm_num : (0:ℝ)≤4/25)
    have E₂ := mul_le_mul (mult h) (deficit h).2.1 (d0 h) (by norm_num : (0:ℝ)≤4/25)
    have C := mul_le_mul_of_nonneg_left lowDen (show 0≤4*δ*L by positivity)
    nlinarith only [E₁,E₂,C,mul_nonneg (sq_nonneg (α i)) (d0 i),mul_nonneg δ0 Lp]
  · have Lb : -(2*δ^2)≤collapseDen α g h i-D := by
      rw [E,le_div_iff₀ dP]
      have m := mul_le_mul (mult i) (deficit i).2.2 (d0 i) (by norm_num : (0:ℝ)≤4/25)
      have p := mul_le_mul_of_nonneg_left lowDen (show 0≤2*δ^2 by positivity)
      nlinarith only [m,p,sq_nonneg δ,mul_nonneg (sq_nonneg (α g)) (d0 g),
        mul_nonneg (sq_nonneg (α h)) (d0 h)]
    nlinarith only [Lb,Dp,pow_le_pow_left₀ δ0 δcap 2]

/-- A conservative exact threshold for collapse of a near-equilateral
normalized planar configuration. The quantitative manuscript cutoff 45
uses the stronger rational certificate. This version needs only that the
group deviations and diameter tend to zero. -/
theorem asymptotic_planar_absorption
    (p α D W k : Fin 3→ℝ) (G b δ : ℝ)
    (p1 : ∑i,p i=1) (a1 : ∑i,α i=1)
    (pband : ∀i,1/5≤p i ∧ p i≤1/2) (aband : ∀i,1/4≤α i ∧ α i≤2/5)
    (bp : 1<b) (bcap : b≤4/3) (root : ∑i,p i/(b-1+2*p i)≤1)
    (δ0 : 0≤δ) (δcap : δ≤1/10000)
    (Dband : ∀i,1≤D i ∧ D i≤2) (k0 : ∀i,0≤k i)
    (Wlower : ∀i,k i/2≤W i)
    (same : ∀i,G*D i=p (crossAfter i)/α (crossAfter i)+p (crossBefore i)/α (crossBefore i)-W i)
    (derr : ∀i,collapseDen α (crossAfter i) (crossBefore i) i-D i≤4*δ*(∑j,k j))
    (dlower : ∀i,1/2≤collapseDen α (crossAfter i) (crossBefore i) i) :
    G≤b := by
  let x := fun i => 1-2*α i
  let w := coreCostWeight p x b
  let L := ∑j,k j
  have pp i : 0<p i := by linarith only [(pband i).1]
  have ap i : 0<α i := by linarith only [(aband i).1]
  have xa i : 1/5≤x i ∧ x i≤1/2 := by dsimp [x]; constructor <;> linarith only [(aband i).1,(aband i).2]
  have xp i : 0<x i := by linarith only [(xa i).1]
  have Lp : 0≤L := sum_nonneg (fun i _ => k0 i)
  have wb i : (3/100:ℝ)≤w i ∧ w i≤1/4 := by
    have den : 0<b-1+2*p i := by linarith only [bp,pp i]
    dsimp [w,coreCostWeight]
    constructor
    · apply (le_div_iff₀ den).mpr
      have ph := (pband i).2
      have mul := mul_le_mul (pband i).1 (xa i).1 (by norm_num) (pp i).le
      nlinarith only [ph,bcap,mul]
    · apply (div_le_iff₀ den).mpr
      have mul := mul_le_mul_of_nonneg_left (xa i).2 (pp i).le
      linarith only [mul,bp]
  have wt : ∑j,w j≤3/4 := by
    simpa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => (wb j).2)
  apply core_cost_absorbs_total_slack p x k b G (32*δ) (1/4) pp xp bp root k0
  · intro i
    let g := crossAfter i
    let h := crossBefore i
    let N := p g/α g+p h/α h
    let DD := collapseDen α g h i
    let c := coreCost p x i
    obtain ⟨gh,gi,hi⟩ := three_cross_different i
    have ce : c=N/DD :=
      (collapseDen_coreCost p α p1 a1 ap (fun j => by linarith only [(aband j).2]) g h i gh gi hi).symm
    have dd : 0<DD := by have H := dlower i; change 1/2≤DD at H; linarith
    have N0 : 0≤N := add_nonneg (div_nonneg (pp g).le (ap g).le) (div_nonneg (pp h).le (ap h).le)
    have each j : p j/α j≤2 := (div_le_iff₀ (ap j)).mpr (by linarith only [(pband j).2,(aband j).1])
    have cb : c≤8 := by
      rw [ce,div_le_iff₀ dd]
      have dL := dlower i
      change 1/2≤DD at dL
      dsimp [N]
      linarith only [each g,each h,dL]
    have Dr : 0<D i := by linarith only [(Dband i).1]
    have proof1 : c*(4*δ*L)≤D i*((32*δ)*L) := by
      have E : 0≤4*δ*L := by positivity
      have H := mul_le_mul_of_nonneg_right cb E
      have J := mul_le_mul_of_nonneg_right (Dband i).1 (show 0≤(32*δ)*L by positivity)
      nlinarith only [H,J]
    have proof2 : D i*(1/4*k i)≤W i := by
      nlinarith only [mul_le_mul_of_nonneg_right (Dband i).2
        (mul_nonneg (by norm_num : (0:ℝ)≤1/4) (k0 i)),Wlower i]
    exact cross_cost_comparison N (W i) (D i) DD c G (4*δ) L (k i) (32*δ) (1/4) Dr
      (same i) (ce ▸ div_mul_cancel₀ N dd.ne')
      (ce ▸ div_nonneg N0 dd.le) (by simpa only [mul_assoc] using derr i) proof1 proof2
  · intro i
    have I := mul_le_mul_of_nonneg_left wt (show 0≤32*δ by positivity)
    change (32*δ)*(∑j,w j)≤1/4*w i
    nlinarith only [I,δcap,(wb i).1]

#print axioms asymptotic_planar_absorption
end
end VolumePaper.PairEnd
