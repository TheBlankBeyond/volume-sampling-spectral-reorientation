import VolumePaper.FixedEndPairRefinedWitness

namespace VolumePaper.FixedEnd.PairLocal.RefinedClusterWitness
open Real Finset
open scoped Real BigOperators
noncomputable section
variable {n : ℕ} {C : ClusterRows n} {G : ℝ} (W : RefinedClusterWitness C G)
include W

theorem forward (g : Fin 3) (i : C.Row g) (j : C.Row (g+1)) :
    728/1000≤sin (C.θ j-C.θ i) ∧ 106/100≤1-cos (C.θ j-C.θ i) ∧
      1-cos (C.θ j-C.θ i)≤169/100 := by
  have B := W.gap g i j
  have A := refined_arc_margins B.1 B.2
  have tπ : refinedAperture≤π := Real.arccos_le_pi _
  have u0 : 0≤C.turnGap g i j := by linarith only [B.1,tπ]
  have hi := Real.cos_le_cos_of_nonneg_of_le_pi u0 tπ B.2
  rw [refined_cos] at hi
  have form : C.turnGap g i j=(C.θ j-C.θ i)+cycleTurn g := by unfold ClusterRows.turnGap; ring
  rw [form,sin_cycleTurn,cos_cycleTurn] at A
  rw [form,cos_cycleTurn] at hi
  exact ⟨A.1,A.2,by linarith only [hi]⟩

theorem midpoint (g : Fin 3) (i j : C.Row g) (k : C.Row (g+1)) (l : C.Row (g+2)) :
    728/1000≤sin (C.θ k-(C.θ i+C.θ j)/2) ∧ sin (C.θ l-(C.θ i+C.θ j)/2)≤-(728/1000) := by
  have I := W.gap g i k
  have J := W.gap g j k
  have eq : g+2+1=g := by fin_cases g <;> decide
  let i' : C.Row (g+2+1) := ⟨i,i.property.trans eq.symm⟩
  let j' : C.Row (g+2+1) := ⟨j,j.property.trans eq.symm⟩
  have K := W.gap (g+2) l i'
  have L := W.gap (g+2) l j'
  let m := (C.θ i+C.θ j)/2
  dsimp only [ClusterRows.turnGap,i',j'] at I J K L
  have f := (refined_arc_margins (u:=(C.θ k-m)+cycleTurn g)
    (by dsimp [m]; linarith only [I.1,J.1]) (by dsimp [m]; linarith only [I.2,J.2])).1
  have b := (refined_arc_margins (u:=(m-C.θ l)+cycleTurn (g+2))
    (by dsimp [m]; linarith only [K.1,L.1]) (by dsimp [m]; linarith only [K.2,L.2])).1
  rw [sin_cycleTurn] at f b
  rw [show m-C.θ l=-(C.θ l-m) by ring,Real.sin_neg] at b
  exact ⟨f,by change sin (C.θ l-m)≤_; linarith only [b]⟩

theorem mass_bands (hn : 45≤n) (g : Fin 3) :
    11≤C.card g ∧ (266/1000≤C.α g ∧ C.α g≤408/1000) ∧
    ((953/1000)*C.p g≤C.α g ∧ C.α g≤(1047/1000)*C.p g) ∧
    (243/1000≤C.p g ∧ C.p g≤431/1000) := by
  have ab := C.α_sine_bounds (σ:=728/1000) (by norm_num) (fun j i k => (W.forward j i k).1) g
  have ab' : 266/1000≤C.α g ∧ C.α g≤408/1000 := by
    norm_num at ab; exact ⟨by linarith only [ab.1],by linarith only [ab.2]⟩
  have h := C.p_α_band (fun i => (W.leverage i).1) (fun i => (W.leverage i).2) g
  have n45 : (45:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr C.n_pos
  have pc : 23/100≤C.p g := by linarith only [h.2,ab'.1]
  have cnt : 11≤C.card g := by
    have b := (le_div_iff₀ np).mp pc
    by_contra! no
    have nc : (C.card g:ℝ)≤10 := by exact_mod_cast (show C.card g≤10 by omega)
    linarith only [nc,b,n45]
  let N : ℝ := C.card g
  have N11 : 11≤N := by dsimp [N]; exact_mod_cast cnt
  have V : ∑i,(C.t i-1)^2≤(104/100)/45 := by
    have E := W.variance
    have lo := mul_le_mul_of_nonneg_left n45 (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (C.t i-1)))
    linarith only [E,lo]
  have Vg : ∑i : C.Row g,(C.t i-1)^2≤(104/100)/45 := by
    apply le_trans _ V
    rw [←C.regroup]
    exact single_le_sum (f:=fun g => ∑i : C.Row g,(C.t i-1)^2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ g)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (C.Row g)) (fun _ => (1:ℝ)) (fun i => C.t i-1)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_sub_distrib] at cs
  change (C.mass g-N)^2≤N*(∑i : C.Row g,(C.t i-1)^2) at cs
  have d : |C.mass g-N|≤(47/1000)*N := by
    have sq := mul_le_mul_of_nonneg_left Vg (show 0≤N by linarith)
    have q : (104/100)/45≤(47/1000)^2*N := by linarith only [N11]
    have z : (C.mass g-N)^2≤((47/1000)*N)^2 := by
      nlinarith only [cs,sq,mul_le_mul_of_nonneg_left q (show 0≤N by linarith)]
    simpa only [abs_of_nonneg (show 0≤(47/1000)*N by linarith)] using (sq_le_sq.mp z)
  have means : (953/1000)*C.p g≤C.α g ∧ C.α g≤(1047/1000)*C.p g := by
    unfold ClusterRows.p ClusterRows.α
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right np,div_le_div_iff_of_pos_right np]
    change (953/1000)*N≤C.mass g ∧ C.mass g≤(1047/1000)*N
    exact ⟨by linarith only [(abs_le.mp d).1],by linarith only [(abs_le.mp d).2]⟩
  exact ⟨cnt,ab',means,by linarith only [ab'.1,means.2],by linarith only [ab'.2,means.1]⟩
end
end VolumePaper.FixedEnd.PairLocal.RefinedClusterWitness
