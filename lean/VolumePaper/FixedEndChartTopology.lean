import VolumePaper.FixedEndChart
import Mathlib.Topology.UniformSpace.HeineCantor

namespace VolumePaper.FixedEnd
open Set Filter
open scoped Topology

variable {n : ℕ}

/-- The head and tail coordinates are ordered separately, with the first
tail coordinate fixed at one. `H` is the set of head indices. -/
def closedChart (H : Finset (Fin n)) (p : Fin n) : Set (Fin n → ℝ) :=
  {w | w ∈ Icc 0 1 ∧ w p=1 ∧
    (∀ i j, i ∈ H → j ∈ H → i≤j → w i≤w j) ∧
    (∀ i j, i ∉ H → j ∉ H → i≤j → w j≤w i)}

def positiveChart (H : Finset (Fin n)) (p : Fin n) : Set (Fin n → ℝ) :=
  closedChart H p ∩ {w | ∀ i, 0<w i}

theorem closedChart_compact (H : Finset (Fin n)) (p : Fin n) : IsCompact (closedChart H p) := by
  have film (i j : Fin n) : IsClosed {w : Fin n → ℝ | w i ≤ w j} :=
    isClosed_le (continuous_apply i) (continuous_apply j)
  have pins : IsClosed {w : Fin n → ℝ | w p=1} :=
    isClosed_eq (continuous_apply p) continuous_const
  have heads : IsClosed {w : Fin n → ℝ | ∀ i ∈ H, ∀ j ∈ H, i≤j → w i≤w j} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => film i j
  have tails : IsClosed {w : Fin n → ℝ | ∀ i ∉ H, ∀ j ∉ H, i≤j → w j≤w i} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => film j i
  refine isCompact_Icc.of_isClosed_subset ?_ (fun w hw => hw.1)
  convert isClosed_Icc.inter (pins.inter (heads.inter tails)) using 1
  ext w
  simp only [closedChart, mem_setOf_eq, mem_inter_iff]
  tauto

theorem chart_raised_coordinates {H : Finset (Fin n)} {p : Fin n}
    {w : Fin n → ℝ} (hw : w ∈ closedChart H p) {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    (fun i => max a (w i)) ∈ positiveChart H p := by
  rcases hw with ⟨⟨h0,h1⟩,hp,hh,ht⟩
  refine ⟨⟨⟨fun _ => ha.le.trans (le_max_left _ _), fun i => max_le ha1 (h1 i)⟩,
    by change max a (w p)=1; rw [hp,max_eq_right ha1], ?_, ?_⟩,
    fun _ => ha.trans_le (le_max_left _ _)⟩
  · intro i j hi hj hij
    exact max_le_max le_rfl (hh i j hi hj hij)
  · intro i j hi hj hij
    exact max_le_max le_rfl (ht i j hi hj hij)

/-- Replacing all zero chart coordinates by a common positive parameter
approaches every point, including faces with both types of zero. -/
theorem closedChart_eq_closure (H : Finset (Fin n)) (p : Fin n) :
    closure (positiveChart H p) = closedChart H p := by
  apply Subset.antisymm
  · exact closure_minimal inter_subset_left (closedChart_compact H p).isClosed
  · intro w hw
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    have app : Tendsto (fun a : ℝ => fun i : Fin n => max a (w i)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hw0 : (0:ℝ) ≤ w i := hw.1.1 i
      simpa only [max_eq_right hw0] using ha.max (tendsto_const_nhds (x := w i))
    have lo : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0<a := self_mem_nhdsWithin
    have hi : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a<1 := ha.eventually_lt_const (show (0:ℝ)<1 by norm_num)
    exact mem_closure_of_tendsto app ((lo.and hi).mono fun _ h => chart_raised_coordinates hw h.1 h.2.le)

theorem chart_minimum_of_extension (H : Finset (Fin n)) (p : Fin n)
    (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f (closedChart H p)) :
    ∃ w ∈ closedChart H p,
      IsMinOn f (closedChart H p) w ∧ f w = sInf (f '' positiveChart H p) := by
  have mem : (1 : Fin n → ℝ) ∈ positiveChart H p := by
    change (1 : Fin n → ℝ) ∈ closedChart H p ∧ ∀ i : Fin n, (0:ℝ)<1
    exact ⟨⟨⟨by norm_num, le_rfl⟩,rfl,fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ => le_rfl⟩, fun _ => zero_lt_one⟩
  obtain ⟨w,hw,hmin⟩ := (closedChart_compact H p).exists_isMinOn ⟨1,mem.1⟩ hf
  refine ⟨w,hw,hmin, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨f 1,1,mem,rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    exact hmin hv.1
  · have a : w ∈ closure (positiveChart H p) := closedChart_eq_closure H p ▸ hw
    have sub : positiveChart H p ⊆ closedChart H p := inter_subset_left
    have hb : BddBelow (f '' positiveChart H p) :=
      ⟨f w, by rintro _ ⟨v,hv,rfl⟩; exact hmin hv.1⟩
    have h : ∀ v ∈ positiveChart H p, sInf (f '' positiveChart H p) ≤ f v :=
      fun v hv => csInf_le hb ⟨v,hv,rfl⟩
    have closed : IsClosed ((closedChart H p).restrict f ⁻¹' Ici (sInf (f '' positiveChart H p))) :=
      isClosed_Ici.preimage hf.restrict
    have memc : (⟨w,hw⟩ : closedChart H p) ∈ closure (Subtype.val ⁻¹' positiveChart H p) := by
      rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr sub]
      exact a
    have side : Subtype.val ⁻¹' positiveChart H p ⊆
        (closedChart H p).restrict f ⁻¹' Ici (sInf (f '' positiveChart H p)) := fun v hv => h v hv
    exact closure_minimal side closed memc

theorem chart_dyadic_uniform_tolerance (H : Finset (Fin n)) (p : Fin n)
    (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f (closedChart H p))
    {ε : ℝ} (he : 0<ε) : ∃ h : ℕ, ∀ v ∈ closedChart H p, ∀ w ∈ closedChart H p,
      (∀ i, |v i-w i|≤(2:ℝ)⁻¹^h) → |f v-f w|<ε := by
  have uc := (closedChart_compact H p).uniformContinuousOn_of_continuous hf
  obtain ⟨δ,hd,closer⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹)
    (by norm_num : (2:ℝ)⁻¹<1)
  obtain ⟨h,hh⟩ := (t.eventually_lt_const hd).exists
  refine ⟨h,fun v hv w hw gap => ?_⟩
  rw [←Real.dist_eq]
  apply closer v hv w hw
  apply (dist_pi_lt_iff hd).mpr
  intro i
  rw [Real.dist_eq]
  exact (gap i).trans_lt hh

end VolumePaper.FixedEnd
