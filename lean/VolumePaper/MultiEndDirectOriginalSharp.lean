import VolumePaper.MultiEndDirectOriginalTransfer
import VolumePaper.MultiEndFiniteAspectCoefficient

namespace VolumePaper.MultiEnd
open Finset Filter Real VolumePaper.Model
open scoped BigOperators Topology

theorem direct_original_sharp_lower {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n i,0<v n i) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A g p : ℝ} (ap : 0<A) (gt : 1<g) (kg : Tendsto k atTop atTop)
    (side : ∀ᶠn in atTop,k n≤m n) (hard : ∀ᶠn in atTop,sqrt (k n:ℝ)*rho (v n) (k n)≤A)
    (replicate : ∀{C M ε : ℝ},0<C → 0<M → 0<ε → ∀(r : ℕ→ℕ) (w : ∀n,Fin (m n)→ℝ),
      (∀n,r n≤k n) → (∀ᶠn in atTop,DirectOriginalCut (r n) (v n) (w n) C M ε) →
      ∃(N h : ℕ→ℕ) (J : ℕ) (F : ℕ→ℝ),DirectSharpPlan k m r N h J w F g p C ε) :
    p*aspectCoefficient g≤liminf
      (fun n=>sqrt (k n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n)))) atTop := by
  let S (n) := ∑j : Fin (m n),v n (j.natAdd (k n))
  let Z (n) := sqrt (k n:ℝ)*rho (v n) (k n)/S n
  let f := aspectCoefficient g
  let K := directRatioCap g
  have fp : 0<f := (coefficient_square gt).1
  have upper : IsBoundedUnder (·≤·) atTop Z := by
    refine ⟨A,eventually_map.mpr ?_⟩
    filter_upwards [kg.eventually_gt_atTop 0,side,hard] with n kp cmp small
    have base := (normalized_mass_bounds kp (kp.trans_le cmp) (v n) (vp n) (norm n)).1
    exact (div_le_iff₀ (zero_lt_one.trans_le base)).mpr (small.trans (le_mul_of_one_le_right ap.le base))
  have lower (t : ℝ) (t0 : 0<t) (t1 : t<1) :
      t*(t*f)*(p*t-(1-t)-(1-t)*K)≤liminf Z atTop := by
    let ε := 1-t
    have ep : 0<ε := sub_pos.mpr t1
    obtain ⟨C,M,cp,mp,r,w,rr,cut⟩ := direct_original_sequence_cut v vp ord norm ap ep kg side hard
    obtain ⟨N,h,J,F,plan⟩ := replicate cp mp ep r w rr cut
    apply le_of_forall_lt_imp_le_of_dense;intro z below
    apply le_liminf_of_le upper.isCoboundedUnder_ge
    exact direct_original_transfer v w vp norm ap cp mp ep.le ep.le gt ep (by dsimp [ε];linarith)
      ep (mul_pos t0 fp) (by simpa only [one_mul] using mul_lt_mul_of_pos_right t1 fp)
      kg side hard rr cut F plan (by simpa only [ε,sub_sub_cancel] using below)
  have tlim : Tendsto (fun t : ℝ=>t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have elim : Tendsto (fun t : ℝ=>1-t) (𝓝[<] 1) (𝓝 0) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub tlim
  have lim : Tendsto (fun t : ℝ=>t*(t*f)*(p*t-(1-t)-(1-t)*K)) (𝓝[<] 1) (𝓝 (p*f)) := by
    simpa only [one_mul,mul_one,sub_zero,zero_mul,mul_comm f p] using
      ((tlim.mul (tlim.mul_const f)).mul (((tlim.const_mul p).sub elim).sub (elim.mul_const K)))
  apply le_of_tendsto lim
  filter_upwards [tlim.eventually_const_lt (by norm_num : (0:ℝ)<1),self_mem_nhdsWithin] with t t0 t1
  exact lower t t0 t1

#print axioms direct_original_sharp_lower
end VolumePaper.MultiEnd
