import VolumePaper.MultiEndFiniteOmissionLower
import VolumePaper.MultiEndFiniteAspectCoefficient

namespace VolumePaper.MultiEnd
open Finset Real Filter VolumePaper.Model
open scoped BigOperators Topology

/-- M4 in its full finite omission aspect for arbitrary original positive
spectra on the normalized bounded-performance sequences of the manuscript. -/
theorem original_finite_omission_M4 {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n j,0<v n j) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A X : ℝ} (ap : 0<A) (xp : 2≤X) (grow : Tendsto m atTop atTop)
    (aspect : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/m n) atTop (𝓝 X))
    (side : ∀ᶠn in atTop,m n≤k n) (hard : ∀ᶠn in atTop,sqrt (m n:ℝ)*rho (v n) (k n)≤A) :
    finiteAspectCoefficient X ≤ liminf
      (fun n=>sqrt (m n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n)))) atTop := by
  let S (n) := ∑j : Fin (m n),v n (j.natAdd (k n))
  let Z (n) := sqrt (m n:ℝ)*rho (v n) (k n)/S n
  have upper : IsBoundedUnder (·≤·) atTop Z := by
    refine ⟨A,eventually_map.mpr ?_⟩
    filter_upwards [grow.eventually_gt_atTop 0,side,hard] with n pn cmp small
    have base := (normalized_mass_bounds (pn.trans_le cmp) pn (v n) (vp n) (norm n)).1
    exact (div_le_iff₀ (zero_lt_one.trans_le base)).mpr (small.trans (le_mul_of_one_le_right ap.le base))
  apply finite_aspect_coefficient_lower xp
  intro b bp less
  have bpos : 0<b := bp
  have gpos : 1<X/(b:ℝ) := (one_lt_div (by exact_mod_cast bpos)).mpr less
  let f := aspectCoefficient (X/b)
  let p := X/(X-1)
  have fp : 0<f := (coefficient_square gpos).1
  have est (t : ℝ) (tp : 0<t) (ts : t<1) : p*(t*t*(t*f))≤liminf Z atTop := by
    apply le_of_forall_lt_imp_le_of_dense; intro z small
    apply le_liminf_of_le upper.isCoboundedUnder_ge
    apply finite_omission_fixed_lower v vp ord norm ap xp grow aspect side hard b bpos less
      (h:=t*f) (δ:=1-t) (ε:=1-t) (mul_pos tp fp) _ (sub_pos.mpr ts) (by linarith)
      (sub_pos.mpr ts) (by linarith) _
    · simpa only [one_mul] using mul_lt_mul_of_pos_right ts fp
    · simpa only [sub_sub_cancel] using small
  have near : Tendsto (fun t : ℝ=>t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℝ=>p*(t*t*(t*f))) (𝓝[<] 1) (𝓝 (p*f)) := by
    simpa only [one_mul] using (((near.mul near).mul (near.mul_const f)).const_mul p)
  apply le_of_tendsto lim
  filter_upwards [near.eventually_const_lt (by norm_num : (0:ℝ)<1),self_mem_nhdsWithin] with t tp ts
  exact est t tp ts

#print axioms original_finite_omission_M4
end VolumePaper.MultiEnd
