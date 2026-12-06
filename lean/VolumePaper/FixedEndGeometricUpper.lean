import VolumePaper.FixedEndGame
import VolumePaper.FixedEndSpectralRows

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Topology Classical
noncomputable section

/-- Positive scalar normalization of the actual physical Schur residual. -/
theorem physical_residual_scale {n : ℕ} (K : Square n) (hp : K.PosDef)
    {c : ℝ} (hc : 0<c) (I : Finset (Fin n)) :
    Model.residual (c • K) I = c*Model.residual K I := by
  have hpr : (principal K⁻¹ Iᶜ).PosDef := hp.inv.submatrix Subtype.val_injective
  unfold Model.residual
  rw [inv_smul_real K hc.ne' hp.det_pos.ne']
  rw [show principal (c⁻¹ • K⁻¹) Iᶜ=c⁻¹ • principal K⁻¹ Iᶜ from rfl,
    inv_smul_real _ (inv_ne_zero hc.ne') hpr.det_pos.ne',inv_inv,trace_smul,smul_eq_mul]

/-- The geometric upper inequality of Appendix A.1 in strict-epigraph form
for the actual maximin over orthogonal orientations. The row count, all head
strengths, total tail mass and individual dust eigenvalues may vary. -/
theorem finite_spike_geometric_upper {r k : ℕ} (n : ℕ → ℕ) (hk : ∀ i, k≤n i)
    (ev : ∀ i, Fin (n i) → ℝ) (e : ∀ i, Fin r ↪ Fin (n i))
    (hpos : ∀ i j, 0<ev i j)
    (S : ℕ → ℝ) (hS : ∀ i, S i=∑ j∈(univ.map (e i))ᶜ, ev i j) (hSp : ∀ i, 0<S i)
    (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0)) (hb : ∀ i j, j∈(univ.map (e i))ᶜ → ev i j/S i≤B i)
    (d : Fin r → ℝ) (hd : ∀ j, Tendsto (fun i => S i/ev i (e i j)) atTop (𝓝 (d j)))
    (G η : ℝ) (hG : extendedDesign k (diagonal d)<(G:EReal)) (hη : 0<η) :
    ∀ᶠ i in atTop, x (ev i) k/S i < 1+G+η := by
  let v (i) (j : Fin (n i)) := ev i j/S i
  let H (i) := matchedPositions (e i)
  let w (i) (j : Fin (n i)) := if j∈H i then 0 else v i j
  have hv i j : 0<v i j := div_pos (hpos _ _) (hSp _)
  have hw i j : 0≤w i j := by dsimp [w]; split <;> positivity [hv i j]
  have wm i : ∑ j, w i j=1 := by
    have ht : (∑ j∈(H i)ᶜ, v i j)=1 := by simp [H,matchedPositions,v,←sum_div,←hS i,(hSp i).ne']
    rw [← ht,show (H i)ᶜ=univ.filter (fun j => j∉H i) by ext; simp,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : j∈H i <;> simp [w,h]
  have ub i : 0≤B i := by
    by_contra! h
    have hz : ∀ j, w i j=0 := by
      intro j
      by_cases hj : j∈H i
      · simp [w,hj]
      · have b := hb i j (mem_compl.mpr hj)
        exact False.elim ((not_lt_of_ge (hv i j).le) (b.trans_lt h))
    simpa [hz] using wm i
  have wB i j : w i j≤B i := by
    by_cases h : j∈H i
    · simpa [w,h] using ub i
    · simpa [w,h,v] using hb i j (mem_compl.mpr h)
  choose O ho J hJ hmax hmin using (fun i => universal_maximin_attained (hk i) (ev i) (hpos i))
  let T (i) := orientation (w i) (O i)
  let U (i) := (O i).submatrix id (e i)
  let A (i) := diagonal (v i ∘ e i)
  let K (i) := orientation (v i) (O i)
  have split i := physical_head_tail_split (e i) (v i) (hv i) (O i) (ho i)
  have hD : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr
    (fun j => ge_of_tendsto' (hd j) (fun i => (div_pos (hSp i) (hpos _ _)).le))
  have di : Tendsto (fun i => (A i)⁻¹) atTop (𝓝 (diagonal d)) := by
    have hi i : (A i)⁻¹=diagonal (fun j => S i/ev i (e i j)) := by
      apply Matrix.inv_eq_right_inv
      rw [show A i=diagonal (v i ∘ e i) from rfl,diagonal_mul_diagonal,← diagonal_one]
      apply congrArg diagonal
      funext j
      change ev i (e i j)/S i*(S i/ev i (e i j))=1
      field_simp [(hSp i).ne',(hpos i _).ne']
    simp_rw [hi]
    exact continuous_id.matrix_diagonal.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hd)
  let q (m : ℕ) := 1/((m:ℝ)+1)
  have qpos (m) : 0<q m := by dsimp [q]; positivity
  have q0 : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : Tendsto (fun m => (1+(k:ℝ)*q m)*(1+(r:ℝ)*q m)*G) atTop (𝓝 G) := by
    have a := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := (k:ℝ))).mul q0)
    have b := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := (r:ℝ))).mul q0)
    simpa using (a.mul b).mul_const G
  obtain ⟨m,hm⟩ := (hn.eventually_lt_const (show G<G+η by linarith)).exists
  let z := q m
  let b := (1+(k:ℝ)*z)*(1+(r:ℝ)*z)
  have zb : 1≤b := by
    apply one_le_mul_of_one_le_of_one_le <;> exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (qpos m).le)
  have hi := normalized_physical_upper n hk K T U A
    (fun i => orientation_posDef _ (hv i) _ (ho i))
    (fun i => posDef_diagonal_iff.mpr (fun j => hv i (e i j)))
    (fun i => (split i).1) (fun i => (split i).2.1) (fun i => (split i).2.2.1)
    (fun i => (split i).2.2.2.1) (fun i => (split i).2.2.2.2.1.trans (wm i))
    (fun i => (split i).2.2.2.2.2.1) O ho w hw wm B wB hB (fun _ => rfl)
    (diagonal d) di z z (b*G) (qpos m) (qpos m) (fun i => (split i).2.2.2.2.2.2 z (qpos m))
    (fun _ p W hp => scaled_design_word (diagonal d) hD p W hp G b hG zb)
  filter_upwards [hi] with i hi
  obtain ⟨I,hI,hcost⟩ := hi
  have rel : K i=(S i)⁻¹ • orientation (ev i) (O i) := by
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul,show K i=orientation (v i) (O i) from rfl,
      pairtail_orient_entry,pairtail_orient_entry,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [v]
    ring
  rw [rel,physical_residual_scale _ (orientation_posDef _ (hpos i) _ (ho i)) (inv_pos.mpr (hSp i))] at hcost
  have le := div_le_div_of_nonneg_right (hmin i I hI) (hSp i).le
  rw [← hmax i] at le
  exact le.trans_lt ((by simpa [div_eq_mul_inv,mul_comm] using hcost :
    Model.residual (orientation (ev i) (O i)) I/S i<1+b*G).trans (by dsimp [b,z]; linarith))

end
end VolumePaper.FixedEnd
