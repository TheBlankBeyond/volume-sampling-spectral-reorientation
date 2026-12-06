import VolumePaper.MultiEndInfiniteOmissionLower

namespace VolumePaper.MultiEnd
open Finset Real Filter VolumePaper.Model
open scoped BigOperators Topology

/-- Universal sharp coefficient in the infinite omission aspect for arbitrary original positive
spectra on the normalized bounded-performance sequences of the manuscript. -/
theorem original_infinite_omission_lower {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n j,0<v n j) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A : ℝ} (ap : 0<A) (grow : Tendsto m atTop atTop)
    (aspect : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/m n) atTop atTop)
    (side : ∀ᶠn in atTop,m n≤k n) (hard : ∀ᶠn in atTop,sqrt (m n:ℝ)*rho (v n) (k n)≤A) :
    universalCoefficient ≤ liminf
      (fun n=>sqrt (m n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n)))) atTop := by
  let S (n) := ∑j : Fin (m n),v n (j.natAdd (k n))
  let Z (n) := sqrt (m n:ℝ)*rho (v n) (k n)/S n
  have upper : IsBoundedUnder (·≤·) atTop Z := by
    refine ⟨A,eventually_map.mpr ?_⟩
    filter_upwards [grow.eventually_gt_atTop 0,side,hard] with n pn cmp small
    have base := (normalized_mass_bounds (pn.trans_le cmp) pn (v n) (vp n) (norm n)).1
    exact (div_le_iff₀ (zero_lt_one.trans_le base)).mpr (small.trans (le_mul_of_one_le_right ap.le base))
  change sSup (aspectCoefficient '' Set.Ioi 1)≤liminf Z atTop
  apply csSup_le (show (aspectCoefficient '' Set.Ioi 1).Nonempty from ⟨aspectCoefficient 2,2,by norm_num,rfl⟩)
  rintro _ ⟨g,gt,rfl⟩
  let f := aspectCoefficient g
  have fp : 0<f := (coefficient_square gt).1
  have est (t : ℝ) (tp : 0<t) (ts : t<1) : t*t*(t*f)≤liminf Z atTop := by
    apply le_of_forall_lt_imp_le_of_dense; intro z small
    apply le_liminf_of_le upper.isCoboundedUnder_ge
    apply infinite_omission_fixed_lower v vp ord norm ap gt grow aspect side hard
      (h:=t*f) (δ:=1-t) (ε:=1-t) (mul_pos tp fp) _ (sub_pos.mpr ts) (by linarith)
      (sub_pos.mpr ts) (by linarith) _
    · simpa only [one_mul] using mul_lt_mul_of_pos_right ts fp
    · simpa only [sub_sub_cancel] using small
  have near : Tendsto (fun t : ℝ=>t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℝ=>t*t*(t*f)) (𝓝[<] 1) (𝓝 f) := by
    simpa only [one_mul] using ((near.mul near).mul (near.mul_const f))
  apply le_of_tendsto lim
  filter_upwards [near.eventually_const_lt (by norm_num : (0:ℝ)<1),self_mem_nhdsWithin] with t tp ts
  exact est t tp ts

#print axioms original_infinite_omission_lower
end VolumePaper.MultiEnd
