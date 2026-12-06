import VolumePaper.FixedEndEffectiveThinning
import VolumePaper.FixedEndEffectiveDirectLower

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

private theorem scaled_covariance {r n : ℕ} (hn : 0<n) (V : RMat n r) (v : Vᵀ*V=(n:ℝ) • (1:Square r)) :
    ∃ U : RMat n r, Parseval U ∧ V=Real.sqrt (n:ℝ) • U := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have rp := Real.sqrt_pos.mpr np
  let U := (Real.sqrt (n:ℝ))⁻¹ • V
  refine ⟨U,?_,?_⟩
  · change Uᵀ*U=1
    simp only [U,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,v,←mul_assoc,
      ←pow_two,inv_pow,Real.sq_sqrt np.le,inv_mul_cancel₀ np.ne',one_smul]
  · simp only [U,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]

private theorem normalized_covariance {r n : ℕ} (U : RMat n r) (h : Parseval U) :
    let V := Real.sqrt (n:ℝ) • U
    Vᵀ*V=(n:ℝ) • (1:Square r) := by
  dsimp only
  simp only [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,←pow_two,
    Real.sq_sqrt (Nat.cast_nonneg _),show Uᵀ*U=1 from h]

private theorem finite_value_limit {r k : ℕ} (F : RMat k r → ℝ) (G cap : ℝ)
    (bounded : ∀ X,F X≤cap)
    (lo : ∀ (n : ℕ → ℕ),Tendsto n atTop atTop → ∀ c<G,
      ∀ᶠ i in atTop, ∃ U : RMat (n i) r, Parseval U ∧ ∀ e : Fin k ↪ Fin (n i), c<F ((Real.sqrt (n i:ℝ) • U).submatrix e id))
    (up : ∀ (n : ℕ → ℕ), (∀ i,0<n i) → (∀ i,k≤n i) → Tendsto n atTop atTop → ∀ c>G,
      ∀ᶠ i in atTop, ∀ U : RMat (n i) r, Parseval U → ∃ e : Fin k ↪ Fin (n i), F ((Real.sqrt (n i:ℝ) • U).submatrix e id)<c) :
    Tendsto (fun N => finiteVirtualValue N F) atTop (𝓝 G) := by
  let n (i : ℕ) := max i (k+1)
  have grows : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => le_max_left i (k+1)) tendsto_id
  have pos i : 0<n i := by dsimp [n]; omega
  have size i : k≤n i := by dsimp [n]; omega
  have agree : (fun N => finiteVirtualValue N F)=ᶠ[atTop] (fun i => finiteVirtualValue (n i) F) := by
    filter_upwards [eventually_ge_atTop (k+1)] with i hi
    simp [n,hi]
  apply (tendsto_congr' agree).mpr
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨t,ct,tG⟩ := exists_between hc
    filter_upwards [lo n grows t tG] with i hi
    obtain ⟨U,hU,score⟩ := hi
    apply ct.trans_le
    apply le_csSup (s:={z : ℝ | ∃ V : RMat (n i) r,Vᵀ*V=(n i:ℝ) • (1 : Square r) ∧
      ∀ e : Fin k ↪ Fin (n i), z≤F (V.submatrix e id)})
    · refine ⟨cap,?_⟩
      rintro y ⟨V,hV,hy⟩
      exact (hy (Fin.castLEEmb (size i))).trans (bounded _)
    · exact ⟨Real.sqrt (n i:ℝ) • U,normalized_covariance U hU,fun e => (score e).le⟩
  · intro c hc
    obtain ⟨t,Gt,tc⟩ := exists_between hc
    filter_upwards [up n pos size grows t Gt,lo n grows (G-1) (by linarith)] with i hi nonempty
    apply lt_of_le_of_lt _ tc
    unfold finiteVirtualValue
    apply csSup_le
    · obtain ⟨U,hU,score⟩ := nonempty
      exact ⟨G-1,Real.sqrt (n i:ℝ) • U,normalized_covariance U hU,fun e => (score e).le⟩
    · rintro y ⟨V,hV,score⟩
      obtain ⟨U,hU,rfl⟩ := scaled_covariance (pos i) V hV
      obtain ⟨e,hE⟩ := hi U hU
      exact (score e).trans hE.le

/-- Convergence of both finite distinct-word values to the ordinary-law games,
for arbitrary rank, including r=0 and either order of k and r. -/
theorem finite_virtual_limits {r k : ℕ} (D B : Square r) (pd : D.PosDef) (s : ℝ) (hs : 0<s) :
    Tendsto (fun N => finiteVirtualValue N (directRidge (k:=k) D)) atTop (𝓝 (extendedDesign k D).toReal) ∧
    Tendsto (fun N => finiteVirtualValue N (inverseRidge (k:=k) s B)) atTop (𝓝 (inverseGame k s B)) := by
  constructor
  · apply finite_value_limit _ _ D⁻¹.trace (fun X => (direct_ridge_bounds D pd X).2)
    · exact fun n g => direct_virtual_lower n g D pd
    · exact fun n p kN g => direct_virtual_uniform_upper n p kN g D pd
  · apply finite_value_limit _ _ ((k:ℝ)/s)
    · intro X
      let Y := X*B
      let R := s • (1 : Square k)
      have p : R.PosDef := Matrix.PosDef.one.smul hs
      have g := Matrix.posSemidef_self_mul_conjTranspose Y
      have q : (R+Y*Yᵀ).PosDef := p.add_posSemidef g
      have h := PairEnd.trace_inv_antitone (R+Y*Yᵀ) R q p (by simpa using g)
      rw [show R=s • (1 : Square k) from rfl,inv_smul_real _ hs.ne' (by simp),inv_one,trace_smul,
        trace_one,Fintype.card_fin,smul_eq_mul] at h
      simpa only [inverseRidge,Y,div_eq_inv_mul] using h
    · exact fun n g => inverse_virtual_lower n g s hs B
    · exact fun n p kN g => inverse_virtual_uniform_upper n p kN g s hs B

/-- For each tolerance the two strict finite tests eventually pass. Once they
pass at a size n with adequate room, they certify both upper estimates in
every dimension N ≥ n. -/
theorem finite_virtual_search {r k : ℕ} (D B : Square r) (pd : D.PosDef) (s : ℝ) (hs : 0<s)
    (ζ : ℝ) (hζ : 0<ζ) :
    let d := (r+1).choose 2
    let c := fun n : ℕ => 1-(d:ℝ)/n
    let F := directRidge (k:=k) D
    let H := inverseRidge (k:=k) s B
    let G := (extendedDesign k D).toReal
    let L := inverseGame k s B
    let test := fun n => finiteVirtualValue n F/c n<G+ζ ∧ finiteVirtualValue n H/c n<L+ζ
    (∀ᶠ n in atTop,test n) ∧ (∀ n, r≤n → k≤n → d<n → test n → ∀ N≥n,
      finiteVirtualValue N F<G+ζ ∧ finiteVirtualValue N H<L+ζ) := by
  dsimp only
  let d := (r+1).choose 2
  let c (n : ℕ) := 1-(d:ℝ)/n
  obtain ⟨fd,fi⟩ := finite_virtual_limits (k:=k) D B pd s hs
  have denom : Tendsto c atTop (𝓝 1) := by
    have t : Tendsto (fun n : ℕ => (d:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [c] using (tendsto_const_nhds (x:=(1:ℝ))).sub t
  constructor
  · have A := (fd.div denom (one_ne_zero : (1:ℝ)≠0))
    have B' := (fi.div denom (one_ne_zero : (1:ℝ)≠0))
    simp only [div_one] at A B'
    exact (A.eventually_lt_const (lt_add_of_pos_right _ hζ)).and (B'.eventually_lt_const (lt_add_of_pos_right _ hζ))
  · intro n rn kn room pass N nN
    have np : 0<(n:ℝ) := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le _) room)
    have cp : 0<c n := sub_pos.mpr ((div_lt_one np).mpr (by exact_mod_cast room))
    obtain ⟨A,B'⟩ := finite_virtual_thinning (rn.trans nN) kn nN room D B pd s hs
    constructor
    · exact ((le_div_iff₀ cp).mpr (by simpa only [mul_comm] using A)).trans_lt pass.1
    · exact ((le_div_iff₀ cp).mpr (by simpa only [mul_comm] using B')).trans_lt pass.2

end
end VolumePaper.FixedEnd

