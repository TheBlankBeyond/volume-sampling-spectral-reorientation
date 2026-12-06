import VolumePaper.MultiEndDirectOriginalSharp

namespace VolumePaper.MultiEnd
open Real Finset Filter VolumePaper.Model
open scoped Topology BigOperators

/-- The full finite-aspect selection clause of M4 on the positive
prescribed spectrum, including the maximum over admissible replications. -/
theorem original_finite_selection_M4 {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n i,0<v n i) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A X : ℝ} (ap : 0<A) (xp : 2≤X) (kg : Tendsto k atTop atTop)
    (asp : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/k n) atTop (𝓝 X))
    (side : ∀ᶠn in atTop,k n≤m n) (hard : ∀ᶠn in atTop,sqrt (k n:ℝ)*rho (v n) (k n)≤A) :
    finiteAspectCoefficient X≤liminf
      (fun n=>sqrt (k n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n)))) atTop := by
  apply finite_aspect_coefficient_lower xp
  intro a ap' small
  have gt : 1<X/(a:ℝ) := (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr small
  apply direct_original_sharp_lower v vp ord norm ap gt kg side hard
  intro C M ε cp mp ep r w rr cut
  have rk := direct_cut_rank_tendsto kg mp.le (cut.mono fun _ a=>⟨a.rank,a.loss⟩)
  obtain ⟨N,P⟩ := direct_finite_sharp_plan w cp xp kg rk rr asp a (by omega) small
  refine ⟨N,fun _=>a,a,fun n=>1+(r n:ℝ)/m n,P.ratio,P.factor,?_⟩
  filter_upwards [P.legal] with n l
  obtain ⟨np,rn,ha,hj,fit,fn,prem,fine⟩ := l
  exact ⟨np,rn,ha,hj,fit,fn,prem,by linarith only [fine,ep]⟩

/-- The infinite-aspect selection clause for the original positive
spectrum, after optimizing the test aspect. -/
theorem original_infinite_selection_lower {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n i,0<v n i) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A : ℝ} (ap : 0<A) (kg : Tendsto k atTop atTop)
    (asp : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/k n) atTop atTop)
    (side : ∀ᶠn in atTop,k n≤m n) (hard : ∀ᶠn in atTop,sqrt (k n:ℝ)*rho (v n) (k n)≤A) :
    universalCoefficient≤liminf
      (fun n=>sqrt (k n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n)))) atTop := by
  change sSup (aspectCoefficient '' Set.Ioi 1)≤_
  apply csSup_le (show (aspectCoefficient '' Set.Ioi 1).Nonempty from ⟨aspectCoefficient 2,2,by norm_num,rfl⟩)
  rintro _ ⟨g,gt,rfl⟩
  rw [←one_mul (aspectCoefficient g)]
  apply direct_original_sharp_lower v vp ord norm ap gt kg side hard
  intro C M ε cp mp ep r w rr cut
  have rk := direct_cut_rank_tendsto kg mp.le (cut.mono fun _ a=>⟨a.rank,a.loss⟩)
  have cap : ∀ᶠn in atTop,(∀i,0≤w n i) ∧ Antitone (w n) ∧ (∑i,w n i)≤M :=
    cut.mono fun n z=>⟨fun _=>(z.positive _).le,z.order,(sum_le_sum (fun i _=>z.phys i)).trans z.bound⟩
  obtain ⟨N,h,J,P⟩ := direct_infinite_sharp_plan w cp gt ep kg rk rr asp cap
  exact ⟨N,h,J,fun _=>1,P⟩

#print axioms original_finite_selection_M4
#print axioms original_infinite_selection_lower
end VolumePaper.MultiEnd
