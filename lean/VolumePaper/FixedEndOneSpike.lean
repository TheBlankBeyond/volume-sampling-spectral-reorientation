import VolumePaper.DiffuseTheorem

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model VolumePaper.Diffuse Filter
open scoped BigOperators Topology
noncomputable section

/-- With one spike the information is scalar. Singular words have infinite loss,
so they are omitted when taking the minimum over the finite words. -/
def scalarLawScore {m : ℕ} (v : Fin m → ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  sInf {z | ∃ f : Fin k → Fin m, 0 < d + ∑ i, (v (f i))^2 ∧
    z = 1 / (d + ∑ i, (v (f i))^2)}

def scalarDesign (k : ℕ) (d : ℝ) : ℝ :=
  sSup {z | ∃ (m : ℕ) (p v : Fin m → ℝ), (∀ i, 0 < p i) ∧
    ∑ i, p i = 1 ∧ ∑ i, p i * (v i)^2 = 1 ∧ z = scalarLawScore v k d}

/-- The full one-dimensional isotropic design optimization allows arbitrary
finite support and repeated observations, including a zero limiting prior. -/
theorem scalar_design_exact {k : ℕ} (hk : 1 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    scalarDesign k d = 1 / (d+k) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hden : 0 < d+k := by linarith
  let scores : Set ℝ := {z | ∃ (m : ℕ) (p v : Fin m → ℝ), (∀ i, 0 < p i) ∧
    ∑ i, p i = 1 ∧ ∑ i, p i * (v i)^2 = 1 ∧ z = scalarLawScore v k d}
  have upper : ∀ z ∈ scores, z ≤ 1 / (d+k) := by
    rintro z ⟨m,p,v,hp,hm,hi,rfl⟩
    have hex : ∃ j, 1 ≤ (v j)^2 := by
      by_contra! h
      have hne : (univ : Finset (Fin m)).Nonempty := by
        by_contra! empty
        simp [empty] at hm
      have lt := sum_lt_sum_of_nonempty hne
        (fun i _ => mul_lt_mul_of_pos_left (h i) (hp i))
      simp [hi,hm] at lt
    obtain ⟨j,hj⟩ := hex
    have hkj : (k:ℝ) ≤ k*(v j)^2 := by nlinarith [mul_nonneg hk'.le (sub_nonneg.mpr hj)]
    apply le_trans (b := 1 / (d+k*(v j)^2))
    · apply csInf_le
      · refine ⟨0,?_⟩
        rintro _ ⟨f,hf,rfl⟩
        positivity
      · exact ⟨fun _ => j,by simpa using (show 0 < d+k*(v j)^2 by linarith), by simp⟩
    · exact one_div_le_one_div_of_le hden (by linarith)
  change sSup scores = _
  apply le_antisymm
  · exact csSup_le ⟨_,1,fun _ => 1,fun _ => 1,by simp,by simp,by simp,rfl⟩ upper
  · have hlaw : scalarLawScore (fun _ : Fin 1 => (1:ℝ)) k d = 1/(d+k) := by
      unfold scalarLawScore
      have he : {z : ℝ | ∃ f : Fin k → Fin 1, 0 < d + ∑ i : Fin k, ((1:ℝ)^2) ∧
          z = 1 / (d + ∑ i : Fin k, ((1:ℝ)^2))} = {1 / (d+k)} := by
        ext z
        simp [hden]
      rw [he,csInf_singleton]
    apply le_csSup ⟨_,upper⟩
    exact ⟨1,fun _ => 1,fun _ => 1,by simp,by simp,by simp,hlaw.symm⟩

/-- Appendix A.1, both physical observables, for one head and arbitrary fixed
selection count. Tail mass, ambient dimension and ordered spectrum may all vary. -/
theorem one_spike_transfer {ι : Type*} {l : Filter ι} {k : ℕ} (hk : 1 ≤ k)
    (n : ι → ℕ) (hkn : ∀ i, k < n i+2)
    (v : (i : ι) → Fin (n i+2) → ℝ) (hv : ∀ i j, 0 < v i j)
    (hs : ∀ i, Antitone (v i)) {d : ℝ} (hd : 0 ≤ d)
    (tail : ι → ℝ) (ht : ∀ i, tail i = ∑ j : Fin (n i+1), v i j.succ)
    (hb : Tendsto (fun i => v i 1 / tail i) l (𝓝 0))
    (ha : Tendsto (fun i => tail i / v i 0) l (𝓝 d)) :
    Tendsto (fun i => x (v i) k / tail i) l (𝓝 (1+scalarDesign k d)) ∧
    Tendsto (fun i => y (v i) k / tail i) l (𝓝 (1+1/(d+k))) := by
  rw [scalar_design_exact hk hd]
  let t := fun i => 1-((k:ℝ)-1)*(v i 1/tail i)
  have htpos (i) : 0 < tail i := by
    rw [ht i]
    exact sum_pos (fun j _ => hv _ _) univ_nonempty
  have hkt : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hden : (k:ℝ)+d ≠ 0 := by linarith
  have htlim : Tendsto t l (𝓝 1) := by
    simpa [t] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds (x := (k:ℝ)-1) |>.mul hb)
  have hup : Tendsto (fun i => 1+1/((k:ℝ)+tail i/v i 0)) l (𝓝 (1+1/(d+k))) := by
    simpa [add_comm d] using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div (tendsto_const_nhds.add ha) hden)
  have hlo : Tendsto (fun i => t i+
      (1-(v i 1/tail i)*(tail i/v i 0))*t i / ((k:ℝ)+(tail i/v i 0)*t i))
      l (𝓝 (1+1/(d+k))) := by
    simpa [add_comm d] using htlim.add
      (((tendsto_const_nhds (x := (1:ℝ))).sub (hb.mul ha) |>.mul htlim).div
        (tendsto_const_nhds (x := (k:ℝ)) |>.add (ha.mul htlim)) (by simpa using hden))
  have bounds : ∀ᶠ i in l,
      t i+(1-(v i 1/tail i)*(tail i/v i 0))*t i / ((k:ℝ)+(tail i/v i 0)*t i)
        ≤ x (v i) k / tail i ∧ x (v i) k/tail i ≤ y (v i) k/tail i ∧
      y (v i) k/tail i ≤ 1+1/((k:ℝ)+tail i/v i 0) := by
    filter_upwards [htlim.eventually_const_lt (by norm_num : (0:ℝ)<1)] with i hi
    let a := v i 0
    let b := v i 1
    let S := tail i
    let D := S-((k:ℝ)-1)*b
    have hS : 0<S := htpos i
    have hA : 0<a := hv i 0
    have hD : D = S*t i := by dsimp [D,t,S,b]; field_simp [(htpos i).ne']
    have hDpos : 0<D := hD ▸ mul_pos hS hi
    have h := (diffuse_finite hk (hkn i) (v i) (hv i) (hs i)).2
    rw [← ht i] at h
    obtain ⟨low,up⟩ := h hDpos
    have hKA : 0 < (k:ℝ)*a + D := add_pos (mul_pos hkt hA) hDpos
    have hKS : 0 < (k:ℝ)*a + S := add_pos (mul_pos hkt hA) hS
    have hdn : 0 < (k:ℝ)+(S/a)*t i := add_pos hkt (mul_pos (div_pos hS hA) hi)
    have hsn : 0 < (k:ℝ)+S/a := add_pos hkt (div_pos hS hA)
    refine ⟨?_,div_le_div_of_nonneg_right (x_le_volume_mean (hkn i) _ (hv i)) hS.le,?_⟩
    · apply le_trans _ (div_le_div_of_nonneg_right low hS.le)
      change t i+(1-(b/S)*(S/a))*t i/((k:ℝ)+(S/a)*t i) ≤
        (D+(a-b)*D/((k:ℝ)*a+D))/S
      apply le_of_eq
      field_simp [hA.ne',hS.ne',hKA.ne',hdn.ne']
      rw [hD]
      ring
    · apply (div_le_div_of_nonneg_right up hS.le).trans
      change (S+a*S/((k:ℝ)*a+S))/S ≤ 1+1/((k:ℝ)+S/a)
      apply le_of_eq
      field_simp [hA.ne',hS.ne',hKS.ne',hsn.ne']
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (bounds.mono fun _ h => h.1.trans h.2.1) (bounds.mono fun _ h => h.2.2)⟩

end
end VolumePaper.FixedEnd
