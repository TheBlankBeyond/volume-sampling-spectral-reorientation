import VolumePaper.UniversalSingleton
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Sym.Card

namespace VolumePaper.FixedEnd
open Finset Filter Set
open scoped BigOperators Topology
noncomputable section

/-- A point of the cube can be replaced without changing its linear moments,
leaving at most one fractional coordinate per moment. Indices label rows and
need not have distinct moment vectors. -/
theorem box_moment_rounding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (p : ι → ℝ) (hp : p ∈ Set.Icc 0 1) :
    ∃ t ∈ Set.Icc (0 : ι → ℝ) 1, (∀ j, ∑ i, t i*v i j = ∑ i, p i*v i j) ∧
      (∑ i, t i) ≤ ∑ i, p i ∧
      (univ.filter (fun i => 0 < t i ∧ t i < 1)).card ≤ Fintype.card κ := by
  classical
  let base : Set (ι → ℝ) := Set.Icc 0 1 ∩ ⋂ j : κ, {x | ∑ i, x i*v i j = ∑ i, p i*v i j}
  have hcbase : IsCompact base := isCompact_Icc.inter_right (isClosed_iInter (fun j =>
    isClosed_eq (by fun_prop) continuous_const))
  have hbp : p ∈ base := ⟨hp,mem_iInter.mpr (fun _ => rfl)⟩
  let mass := fun x : ι → ℝ => ∑ i, x i
  have hmass : Continuous mass := by unfold mass; fun_prop
  obtain ⟨y,hy,hmin⟩ := hcbase.exists_isMinOn ⟨p,hbp⟩ hmass.continuousOn
  let S := base ∩ {x | mass x = mass y}
  have hsc : IsCompact S := hcbase.inter_right (isClosed_eq hmass continuous_const)
  let q := fun x : ι → ℝ => ∑ i, (x i)^2
  obtain ⟨t,ht',hmax⟩ := hsc.exists_isMaxOn ⟨y,hy,rfl⟩ (show ContinuousOn q S by
    unfold q; fun_prop)
  have ht : t ∈ base := ht'.1
  have hmt : mass t=mass y := ht'.2
  refine ⟨t,ht.1,(fun j => mem_iInter.mp ht.2 j),hmt.le.trans (hmin hbp),?_⟩
  let F := univ.filter (fun i => 0 < t i ∧ t i < 1)
  by_contra! hcard
  have hdep : ¬LinearIndependent ℝ (fun i : F => v i.val) := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Fintype.card_coe,Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,
      card_univ,nsmul_eq_mul,mul_one] at hh
    exact hcard.not_ge (by simpa [F] using hh)
  obtain ⟨g,hg,i₀,hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let u := (Subtype.val : F → ι).extend g 0
  have hinside (i : F) : u i.val = g i := Subtype.val_injective.extend_apply ..
  have hout (i : ι) (hi : i ∉ F) : u i=0 := by
    apply Function.extend_apply'
    simpa using hi
  have hu (j : κ) : ∑ i, u i*v i j=0 := by
    rw [← sum_subset (subset_univ F) (fun i _ hi => by rw [hout i hi,zero_mul])]
    have eq := congrFun hg j
    rw [← sum_attach F]
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hinside] using eq
  let path := fun (a : ℝ) (i : ι) => t i+a*u i
  have small (i : ι) : ∀ᶠ a in 𝓝 (0 : ℝ), path a i ∈ Set.Icc 0 1 := by
    by_cases hi : i ∈ F
    · have hmem := (mem_filter.mp hi).2
      have hlim : Tendsto (fun a => path a i) (𝓝 0) (𝓝 (t i)) := by
        simpa [path] using (tendsto_const_nhds (x := t i)).add
          ((tendsto_id (x := 𝓝 (0:ℝ))).mul (tendsto_const_nhds (x := u i)))
      exact (hlim.eventually (Icc_mem_nhds hmem.1 hmem.2))
    · exact Eventually.of_forall (fun a => by
        simp only [path,hout i hi,mul_zero,add_zero]; exact ⟨ht.1.1 i,ht.1.2 i⟩)
  have inS : ∀ᶠ a in 𝓝 (0:ℝ), path a ∈ base := by
    filter_upwards [eventually_all.mpr small] with a ha
    refine ⟨⟨fun i => (ha i).1,fun i => (ha i).2⟩,mem_iInter.mpr ?_⟩
    intro j
    change ∑ i, (t i+a*u i)*v i j=_
    simp_rw [add_mul,mul_assoc, sum_add_distrib,← mul_sum,hu,mul_zero,add_zero]
    exact mem_iInter.mp ht.2 j
  have inSneg : ∀ᶠ a in 𝓝 (0:ℝ), path (-a) ∈ base := by
    exact (show Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) by
      simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg).eventually inS
  have positive : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<a := self_mem_nhdsWithin
  obtain ⟨a,ha,hp',hm'⟩ := (positive.and
    ((inS.and inSneg).filter_mono nhdsWithin_le_nhds)).exists
  have avg : mass (path a)+mass (path (-a))=2*mass t := by
    simp only [mass,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [path]
    ring
  have pmin : mass y ≤ mass (path a) := hmin hp'
  have mmin : mass y ≤ mass (path (-a)) := hmin hm'
  have plus := hmax (show path a ∈ S from ⟨hp',by change mass _=mass y; linarith⟩)
  have minus := hmax (show path (-a) ∈ S from ⟨hm',by change mass _=mass y; linarith⟩)
  have eq : q (path a)+q (path (-a)) = 2*q t+2*a^2*(∑ i, (u i)^2) := by
    simp only [q,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [path]
    ring
  have uPos : 0 < ∑ i, (u i)^2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i₀.val,mem_univ _,sq_pos_of_ne_zero (by rwa [hinside])⟩
  change q (path a) ≤ q t at plus
  change q (path (-a)) ≤ q t at minus
  nlinarith only [eq,plus,minus,mul_pos (sq_pos_of_pos ha) uPos]

/-- Preserve every moment and the exact integer total, retaining at most
the integer total plus the number of original moment coordinates. -/
theorem integer_mass_thinning {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (p : ι → ℝ) (hp : p ∈ Set.Icc 0 1) (B : ℕ)
    (hm : ∑ i, p i = B) :
    ∃ t ∈ Set.Icc (0 : ι → ℝ) 1, (∑ i, t i = B) ∧
      (∀ j, ∑ i, t i*v i j = ∑ i, p i*v i j) ∧
      (univ.filter (fun i => 0 < t i)).card ≤ B+Fintype.card κ := by
  classical
  let w (i : ι) : Option κ → ℝ := fun j => j.elim 1 (v i)
  obtain ⟨t,ht,hv,_,hf⟩ := box_moment_rounding w p hp
  have hmass : ∑ i, t i = B := by simpa [w,hm] using hv none
  refine ⟨t,ht,hmass,fun j => by simpa [w] using hv (some j),?_⟩
  let W := univ.filter (fun i => t i=1)
  let F := univ.filter (fun i => 0<t i ∧ t i<1)
  have eq : univ.filter (fun i => 0<t i) = W ∪ F := by
    ext i
    have his := ht.2 i
    change t i ≤ 1 at his
    simp only [W,F,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · intro h
      rcases his.lt_or_eq with hlt|he
      · exact Or.inr ⟨h,hlt⟩
      · exact Or.inl he
    · rintro (he|h)
      · rw [he]; norm_num
      · exact h.1
  have disj : Disjoint W F := by
    apply Finset.disjoint_left.mpr
    intro i hW hF
    exact (mem_filter.mp hF).2.2.ne (mem_filter.mp hW).2
  have hWsum : ∑ i ∈ W, t i = (W.card:ℝ) := by
    convert sum_congr (s₁ := W) (s₂ := W) rfl (fun i hi => (mem_filter.mp hi).2) using 1
    simp
  have hWF : (W.card:ℝ) + ∑ i ∈ F, t i ≤ B := by
    rw [← hmass,← hWsum,← sum_union disj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ht.1 i)
  rw [eq,card_union_of_disjoint disj]
  by_cases h : F.Nonempty
  · have hfpos := sum_pos (s := F) (fun i hi => (mem_filter.mp hi).2.1) h
    have hsmall : W.card < B := by exact_mod_cast (by linarith : (W.card:ℝ)<B)
    change F.card ≤ _ at hf
    rw [Fintype.card_option] at hf
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he] at hWF ⊢
    simp at hWF ⊢
    have hb : W.card ≤ B := by exact_mod_cast hWF
    omega

/-- The row attenuation in Corollary 11.2. For an N-row frame with covariance
N I, choose B=n-d_r. At most n original labels retain positive weight and
their attenuated covariance is B I. Every matrix entry is preserved using the
d_r unordered coordinate pairs, including the diagonal. -/
theorem thin_frame_rows {N r : ℕ} (hN : 0 < N) (V : VolumePaper.Model.RMat N r)
    (hV : ∀ a b, ∑ i, V i a * V i b = if a=b then (N:ℝ) else 0)
    (B : ℕ) (hB : B ≤ N) :
    ∃ t ∈ Set.Icc (0 : Fin N → ℝ) 1,
      (∀ a b, ∑ i, t i * (V i a * V i b) = if a=b then (B:ℝ) else 0) ∧
      (univ.filter (fun i => 0<t i)).card ≤ B+(r+1).choose 2 := by
  let p := fun _ : Fin N => (B:ℝ)/N
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : p ∈ Set.Icc 0 1 := ⟨fun _ => div_nonneg (Nat.cast_nonneg _) hn.le,
    fun _ => (div_le_one hn).mpr (by exact_mod_cast hB)⟩
  let v (i : Fin N) : Sym2 (Fin r) → ℝ := Sym2.lift
    ⟨fun a b => V i a*V i b,fun a b => mul_comm _ _⟩
  obtain ⟨t,ht,_,hm,hc⟩ := integer_mass_thinning v p hp B (by simp [p]; field_simp)
  refine ⟨t,ht,?_,by simpa [Sym2.card] using hc⟩
  intro a b
  have eq := hm (Sym2.mk a b)
  change ∑ i, t i*(V i a*V i b) = ∑ i, ((B:ℝ)/N)*(V i a*V i b) at eq
  rw [eq,← mul_sum,hV]
  by_cases hab : a=b <;> simp [hab,hn.ne']

/-- Covariance-preserving thinning of ordinary isotropic laws. Direct
thinning may decrease the total mass. Inverse thinning preserves it exactly.
On the direct side divide t by its total and multiply each row by the square
root of that total to recover positive probabilities on the surviving rows. -/
theorem thin_isotropic_law {m r : ℕ} (hr : 0<r) (V : VolumePaper.Model.RMat m r)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i=1)
    (hiso : ∀ a b, ∑ i, p i*(V i a*V i b) = if a=b then 1 else 0) :
    let iso := fun t : Fin m → ℝ => ∀ a b,
      ∑ i, t i*(V i a*V i b) = if a=b then 1 else 0
    (∃ t ∈ Set.Icc (0 : Fin m → ℝ) 1, iso t ∧
      0 < ∑ i, t i ∧ (∑ i, t i) ≤ 1 ∧
      (univ.filter (fun i => 0<t i)).card ≤ (r+1).choose 2) ∧
    (∃ t ∈ Set.Icc (0 : Fin m → ℝ) 1, iso t ∧
      (∑ i, t i)=1 ∧ (univ.filter (fun i => 0<t i)).card ≤ (r+1).choose 2+1) := by
  classical
  let v (i : Fin m) : Sym2 (Fin r) → ℝ := Sym2.lift
    ⟨fun a b => V i a*V i b,fun a b => mul_comm _ _⟩
  have hpp : p ∈ Set.Icc 0 1 := ⟨hp,fun i => (single_le_sum
    (s := univ) (fun j _ => hp j) (Finset.mem_univ i)).trans hm.le⟩
  constructor
  · obtain ⟨t,ht,hv,hm',hf⟩ := box_moment_rounding v p hpp
    rw [hm] at hm'
    have hi (a b : Fin r) : ∑ i, t i*(V i a*V i b) = if a=b then 1 else 0 :=
      (hv (Sym2.mk a b)).trans (hiso a b)
    have hpos : 0 < ∑ i, t i := by
      by_contra! h
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht.1 i)).mp
        (le_antisymm h (sum_nonneg (fun i _ => ht.1 i)))
      let a : Fin r := ⟨0,hr⟩
      have hbad := hi a a
      simp [fun i => hzero i (Finset.mem_univ i)] at hbad
    refine ⟨t,ht,hi,hpos,hm',?_⟩
    by_cases hone : ∃ i, t i=1
    · obtain ⟨i,hi⟩ := hone
      have hpoint : univ.filter (fun j => 0<t j) ⊆ {i} := by
        intro j hj
        by_contra! h
        have hne : i≠j := by simpa [eq_comm] using h
        have bound : ∑ a ∈ ({i,j} : Finset (Fin m)), t a ≤ ∑ a, t a :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => ht.1 a)
        simp [hne,hi] at bound
        have hj' := (Finset.mem_filter.mp hj).2
        linarith
      have hb := Finset.card_le_card hpoint
      have hh : 0 < (r+1).choose 2 := Nat.choose_pos (by omega)
      simp at hb
      omega
    · have eq : univ.filter (fun i => 0<t i) = univ.filter (fun i => 0<t i ∧ t i<1) :=
        filter_congr (fun i _ => ⟨fun h => ⟨h,lt_of_le_of_ne (ht.2 i) (fun hi => hone ⟨i,hi⟩)⟩,And.left⟩)
      rw [eq]
      simpa [Sym2.card] using hf
  · obtain ⟨t,ht,tm,hv,hc⟩ := integer_mass_thinning v p hpp 1 (by simpa using hm)
    exact ⟨t,ht,fun a b => (hv (Sym2.mk a b)).trans (hiso a b),by simpa using tm,
      by simpa [Sym2.card,add_comm] using hc⟩

end
end VolumePaper.FixedEnd
