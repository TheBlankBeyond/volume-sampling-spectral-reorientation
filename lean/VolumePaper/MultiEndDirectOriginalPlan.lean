import VolumePaper.MultiEndDirectOriginalCut
import VolumePaper.MultiEndDirectTailAverages
import VolumePaper.MultiEndDirectInfiniteReplication
import VolumePaper.MultiEndDirectRatioGeometry

namespace VolumePaper.MultiEnd
open Real Filter Finset VolumePaper.Model
open scoped Topology BigOperators

/-- Replication geometry expressed in physical tail indices. -/
structure DirectSharpPlan (k m r N h : ℕ→ℕ) (J : ℕ) (w : ∀n,Fin (m n)→ℝ)
    (F : ℕ→ℝ) (g p C η : ℝ) : Prop where
  ratio : Tendsto (fun n=>(N n:ℝ)/(k n:ℝ)) atTop (𝓝 g)
  factor : Tendsto F atTop (𝓝 p)
  legal : ∀ᶠn in atTop,0<N n ∧ r n≤N n ∧ 1≤h n ∧ h n≤J ∧ h n*N n-r n≤m n ∧
    0≤F n ∧ F n≤1+(r n:ℝ)/m n ∧
    min (((m n-(h n*N n-r n):ℕ):ℝ)*(C/k n))
      (((h n*N n:ℕ):ℝ)*extendedTail (w n) (h n*N n-r n))≤η+(J:ℝ)*C/k n

theorem direct_finite_sharp_plan {k m r : ℕ→ℕ} (w : ∀n,Fin (m n)→ℝ) {C X : ℝ}
    (cp : 0<C) (xp : 2≤X) (gk : Tendsto k atTop atTop)
    (rk : Tendsto (fun n=>(r n:ℝ)/k n) atTop (𝓝 1)) (rr : ∀n,r n≤k n)
    (asp : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/k n) atTop (𝓝 X))
    (h : ℕ) (hp : 0<h) (small : (h:ℝ)<X) :
    ∃ N : ℕ→ℕ,DirectSharpPlan k m r N (fun _=>h) h w
      (fun n=>1+(r n:ℝ)/m n) (X/h) (X/(X-1)) C 0 := by
  let N (n) := (r n+m n)/h
  obtain ⟨_,legal,ratio⟩ := direct_finite_replication gk xp h hp small asp rk (Eventually.of_forall rr)
  refine ⟨N,ratio,finite_direct_row_prefactor gk xp asp rk,?_⟩
  filter_upwards [legal] with n hle
  obtain ⟨rn,np,_,fit,yh⟩ := hle
  refine ⟨np,rn,hp,le_rfl,fit,by positivity,le_rfl,(min_le_left _ _).trans ?_⟩
  rw [zero_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr yh.le) (div_nonneg cp.le (Nat.cast_nonneg _))

theorem direct_infinite_sharp_plan {k m r : ℕ→ℕ} (w : ∀n,Fin (m n)→ℝ) {C M η g : ℝ}
    (cp : 0<C) (gt : 1<g) (ep : 0<η) (gk : Tendsto k atTop atTop)
    (rk : Tendsto (fun n=>(r n:ℝ)/k n) atTop (𝓝 1)) (rr : ∀n,r n≤k n)
    (asp : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/k n) atTop atTop)
    (bound : ∀ᶠn in atTop,(∀i,0≤w n i) ∧ Antitone (w n) ∧ (∑i,w n i)≤M) :
    ∃ (N h : ℕ→ℕ) (J : ℕ),DirectSharpPlan k m r N h J w (fun _=>1) g 1 C η := by
  have rg := growing_nat_of_positive_ratio gk zero_lt_one rk
  obtain ⟨N,h,J,shape,legal⟩ := direct_infinite_replication w rg (Eventually.of_forall rr) asp gt ep bound
  have ratio : Tendsto (fun n=>(N n:ℝ)/k n) atTop (𝓝 g) := by
    apply (show Tendsto (fun n=>(N n:ℝ)/r n*((r n:ℝ)/k n)) atTop (𝓝 g) from by simpa using shape.mul rk).congr'
    filter_upwards [rg.eventually_gt_atTop 0] with n rp
    rw [←mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr rp.ne')]
  refine ⟨N,h,J,ratio,tendsto_const_nhds,?_⟩
  filter_upwards [legal] with n hle
  obtain ⟨np,rn,hp,hj,fit,tail⟩ := hle
  exact ⟨np,rn,hp,hj,fit,zero_le_one,le_add_of_nonneg_right (by positivity),
    (min_le_right _ _).trans (tail.trans (le_add_of_nonneg_right (by positivity)))⟩

#print axioms direct_finite_sharp_plan
#print axioms direct_infinite_sharp_plan
end VolumePaper.MultiEnd
