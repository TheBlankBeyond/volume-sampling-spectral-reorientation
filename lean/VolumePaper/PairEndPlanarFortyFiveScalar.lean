import VolumePaper.PairEndPlanarAsymptoticAbsorb

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

private theorem ratio_of_cluster_masses (a b : ℝ)
    (al : 266/1000≤a) (au : a≤408/1000) (bl : 266/1000≤b) (bu : b≤408/1000) :
    a^2+b^2≤(11/5)*a*b := by
  have ap : 0<a := by linarith only [al]
  have bp : 0<b := by linarith only [bl]
  let R : ℝ := (408/1000)/(266/1000)
  have go (x y : ℝ) (yl : 266/1000≤y) (xu : x≤408/1000) (hyx : y≤x) :
      x^2+y^2≤(11/5)*x*y := by
    have yp : 0<y := by linarith only [yl]
    let t := x/y
    have t1 : 1≤t := (one_le_div yp).mpr hyx
    have tp : 0<t := by linarith only [t1]
    have tr : t≤R := (div_le_iff₀ yp).mpr (by norm_num [R]; linarith only [yl,xu])
    have R0 : 1≤R := by norm_num [R]
    have Rp : 0<R := by norm_num [R]
    have eq : (R+R⁻¹)-(t+t⁻¹)=(R-t)*(R*t-1)/(R*t) := by
      field_simp [Rp.ne',tp.ne']
      ring
    have prod : 0≤R*t-1 := by
      nlinarith only [mul_le_mul R0 t1 (by norm_num : (0:ℝ)≤1) Rp.le]
    have desc : t+t⁻¹≤R+R⁻¹ :=
      sub_nonneg.mp (eq ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr tr) prod) (mul_nonneg Rp.le tp.le))
    have cap : t+t⁻¹≤11/5 := desc.trans (by norm_num [R])
    have scaled := mul_le_mul_of_nonneg_right cap tp.le
    rw [add_mul,inv_mul_cancel₀ tp.ne'] at scaled
    have cap' : t*t+1≤(11/5)*t := scaled
    dsimp [t] at cap'
    have r := mul_le_mul_of_nonneg_right cap' (sq_nonneg y)
    have EE : (x/y*(x/y)+1)*y^2=x^2+y^2 := by field_simp [yp.ne']
    have EF : (11/5*(x/y))*y^2=11/5*x*y := by field_simp [yp.ne']
    rwa [EE,EF] at r
  rcases le_total a b with h|h
  · nlinarith only [go b a al bu h]
  · exact go a b bl au h

/-- The denominator perturbation at the forty-five-row constants.
This bound uses the actual centered means and keeps their leverage masses. -/
theorem fortyfive_planar_distortion (α X Y : Fin 3→ℝ) (δ L : ℝ)
    (norm : ∑i,α i=1) (aband : ∀i,266/1000≤α i ∧ α i≤408/1000)
    (cx : ∑i,α i*X i=0) (cy : ∑i,α i*Y i=0)
    (δ0 : 0≤δ) (δcap : δ≤26/1000) (Lp : 0≤L)
    (deficit : ∀i,0≤1-(X i^2+Y i^2) ∧ 1-(X i^2+Y i^2)≤(76/100)*δ*L ∧ 1-(X i^2+Y i^2)≤δ^2)
    (i : Fin 3)
    (D0 : 106/100≤1-(X (crossAfter i)*X (crossBefore i)+Y (crossAfter i)*Y (crossBefore i))) :
    let g := crossAfter i
    let h := crossBefore i
    let D := 1-(X g*X h+Y g*Y h)
    collapseDen α g h i-D≤(11/10)*(76/100)*δ*L ∧ 105/100≤collapseDen α g h i := by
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
  have Dp : 106/100≤D := D0
  have lowDen : (14/100:ℝ)≤2*α g*α h := by
    nlinarith only [mul_le_mul (aband g).1 (aband h).1 (by norm_num : (0:ℝ)≤266/1000) (ap g).le]
  have mult j : (α j)^2≤17/100 := by
    nlinarith only [pow_le_pow_left₀ (ap j).le (aband j).2 2]
  have d0 j : 0≤e j := (deficit j).1
  change collapseDen α g h i-D≤(11/10)*(76/100)*δ*L ∧ 105/100≤collapseDen α g h i
  constructor
  · rw [E,div_le_iff₀ dP]
    have E₁ := mul_le_mul_of_nonneg_left (deficit g).2.1 (sq_nonneg (α g))
    have E₂ := mul_le_mul_of_nonneg_left (deficit h).2.1 (sq_nonneg (α h))
    have rb := ratio_of_cluster_masses (α g) (α h) (aband g).1 (aband g).2 (aband h).1 (aband h).2
    have Q := mul_le_mul_of_nonneg_right rb (show 0≤(76/100)*δ*L by positivity)
    nlinarith only [E₁,E₂,Q,mul_nonneg (sq_nonneg (α i)) (d0 i)]
  · have Lb : -(2*δ^2)≤collapseDen α g h i-D := by
      rw [E,le_div_iff₀ dP]
      have m := mul_le_mul (mult i) (deficit i).2.2 (d0 i) (by norm_num : (0:ℝ)≤17/100)
      have p := mul_le_mul_of_nonneg_left lowDen (show 0≤2*δ^2 by positivity)
      nlinarith only [m,p,sq_nonneg δ,mul_nonneg (sq_nonneg (α g)) (d0 g),
        mul_nonneg (sq_nonneg (α h)) (d0 h)]
    nlinarith only [Lb,Dp,pow_le_pow_left₀ δ0 δcap 2]

/-- Exact rational absorption for the forty-five-row certificate. The
weights test the balanced finite root directly, which sharpens the
uniform bound on their total and leaves a strict rational margin. -/
theorem fortyfive_planar_absorption
    (p α D W e : Fin 3→ℝ) (G b δ : ℝ)
    (p1 : ∑i,p i=1) (a1 : ∑i,α i=1)
    (pband : ∀i,243/1000≤p i ∧ p i≤431/1000)
    (aband : ∀i,266/1000≤α i ∧ α i≤408/1000)
    (means : ∀i,(953/1000)*p i≤α i ∧ α i≤(1047/1000)*p i)
    (bmin : 1333/1000≤b) (bcap : b≤4/3) (root : ∑i,p i/(b-1+2*p i)≤1)
    (δ0 : 0≤δ) (δcap : δ≤26/1000)
    (Dband : ∀i,106/100≤D i ∧ D i≤169/100) (e0 : ∀i,0≤e i)
    (Wlower : ∀i,(65/100)*e i≤W i)
    (same : ∀i,G*D i=p (crossAfter i)/α (crossAfter i)+p (crossBefore i)/α (crossBefore i)-W i)
    (derr : ∀i,collapseDen α (crossAfter i) (crossBefore i) i-D i≤(11/10)*(76/100)*δ*(∑j,e j))
    (dlower : ∀i,105/100≤collapseDen α (crossAfter i) (crossBefore i) i) :
    G≤b := by
  let x := fun i => 1-2*α i
  let w := coreCostWeight p x b
  let L := ∑j,e j
  have bp : 1<b := by linarith only [bmin]
  have pp i : 0<p i := by linarith only [(pband i).1]
  have ap i : 0<α i := by linarith only [(aband i).1]
  have xp i : 0<x i := by dsimp [x]; linarith only [(aband i).2]
  have Lp : 0≤L := sum_nonneg (fun i _ => e0 i)
  have eachProd (i) : (75/1000:ℝ)≤α i*x i ∧ α i*x i≤1/8 := by
    dsimp [x]
    have z := mul_nonneg (sub_nonneg.mpr (aband i).1) (sub_nonneg.mpr (aband i).2)
    exact ⟨by nlinarith only [z,(aband i).2],by nlinarith only [sq_nonneg (α i-1/4)]⟩
  have wb i : (59/1000:ℝ)≤w i ∧ w i≤161/1000 := by
    have den : 0<b-1+2*p i := by linarith only [bp,pp i]
    have y := mul_le_mul_of_nonneg_right (means i).1 (xp i).le
    have z := mul_le_mul_of_nonneg_right (means i).2 (xp i).le
    have form : (71/1000:ℝ)≤p i*x i ∧ p i*x i≤132/1000 := by
      exact ⟨by nlinarith only [z,(eachProd i).1],by nlinarith only [y,(eachProd i).2]⟩
    dsimp [w,coreCostWeight]
    constructor
    · exact (le_div_iff₀ den).mpr (by linarith only [form.1,bcap,(pband i).2])
    · exact (div_le_iff₀ den).mpr (by
        have tight : p i*x i≤1312/10000 := by nlinarith only [y,(eachProd i).2]
        linarith only [tight,bmin,(pband i).1])
  have wt : ∑j,w j≤483/1000 := by
    have H := sum_le_sum (s:=univ) (fun j _ => (wb j).2)
    norm_num [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H ⊢
    exact H
  apply core_cost_absorbs_total_slack p x e b G ((8/5)*δ) (38/100) pp xp bp root e0
  · intro i
    let g := crossAfter i
    let h := crossBefore i
    let N := p g/α g+p h/α h
    let DD := collapseDen α g h i
    let c := coreCost p x i
    have ne : g≠h ∧ g≠i ∧ h≠i := by fin_cases i <;> decide
    have ce : c=N/DD :=
      (collapseDen_coreCost p α p1 a1 ap (fun j => by linarith only [(aband j).2]) g h i ne.1 ne.2.1 ne.2.2).symm
    have dh : 105/100≤DD := dlower i
    have dd : 0<DD := by linarith only [dh]
    have N0 : 0≤N := add_nonneg (div_nonneg (pp g).le (ap g).le) (div_nonneg (pp h).le (ap h).le)
    have each j : p j/α j≤105/100 := (div_le_iff₀ (ap j)).mpr (by
      nlinarith only [(means j).1,pp j])
    have cb : c≤2 := by
      rw [ce,div_le_iff₀ dd]
      dsimp [N]
      linarith only [each g,each h,dh]
    have Dr : 0<D i := by linarith only [(Dband i).1]
    have proof1 : c*((11/10*(76/100))*δ*L)≤D i*((8/5*δ)*L) := by
      have E : 0≤(11/10*(76/100))*δ*L := by positivity
      have H := mul_le_mul_of_nonneg_right cb E
      have J := mul_le_mul_of_nonneg_right (Dband i).1 (show 0≤(8/5*δ)*L by positivity)
      nlinarith only [H,J,mul_nonneg δ0 Lp]
    have proof2 : D i*(38/100*e i)≤W i := by
      nlinarith only [mul_le_mul_of_nonneg_right (Dband i).2
        (mul_nonneg (by norm_num : (0:ℝ)≤38/100) (e0 i)),Wlower i,e0 i]
    exact cross_cost_comparison N (W i) (D i) DD c G ((11/10*(76/100))*δ) L (e i) (8/5*δ) (38/100) Dr
      (same i) (ce ▸ div_mul_cancel₀ N dd.ne')
      (ce ▸ div_nonneg N0 dd.le) (derr i) proof1 proof2
  · intro i
    have I := mul_le_mul_of_nonneg_left wt (show 0≤(8/5)*δ by positivity)
    change (8/5*δ)*(∑j,w j)≤38/100*w i
    nlinarith only [I,δcap,(wb i).1]

#print axioms fortyfive_planar_distortion
#print axioms fortyfive_planar_absorption
end
end VolumePaper.PairEnd
