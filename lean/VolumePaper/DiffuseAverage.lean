import VolumePaper.PhysicalRidgeTheorem
import VolumePaper.PairTailSpectralData
import VolumePaper.MeanLimit
import VolumePaper.FrameExtension

namespace VolumePaper.Diffuse
open Matrix Finset Polynomial VolumePaper.Model VolumePaper.Ridge
open scoped BigOperators
noncomputable section

private theorem minor_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hd : 0<Fintype.card ι) (hA : A.det≠0) :
    minorSum (Fintype.card ι - 1) A = A.det*A⁻¹.trace := by
  have hfac : pencilPoly A = C A.det * (1 + (X : ℝ[X]) • A⁻¹.map C).det := by
    rw [pencilPoly, (C : ℝ →+* ℝ[X]).map_det, ← det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, RingHom.mapMatrix_apply, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]
    simp
  rw [← pencilPoly_coeff_one A hd,hfac,coeff_C_mul,Matrix.coeff_det_one_add_X_smul_one]

private theorem minor_restrict {n : ℕ} (A : Square n) (J : Finset (Fin n)) (m : ℕ) :
    minorSum m (principal A J) =
      ∑ S : Finset (Fin n) with S.card=m, if S⊆J then minor A S else 0 := by
  classical
  let B := (1 : Square n).submatrix id (Subtype.val : J → Fin n)
  let v := fun i : Fin n => if i∈J then (1:ℝ) else 0
  have toL : Bᵀ = (1 : Square n).submatrix (Subtype.val : J → Fin n) id := by
    simp [B,transpose_submatrix]
  have comp : Bᵀ*A*B=principal A J := by
    rw [toL]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * A *
      (1 : Square n).submatrix (Equiv.refl _) Subtype.val = _
    rw [one_submatrix_mul,mul_submatrix_one]; rfl
  have proj : B*Bᵀ=diagonal v := by
    ext i j
    change (∑ t : J, (1 : Square n) i t * (1 : Square n) j t) = _
    rw [sum_coe_sort J (fun t => (1 : Square n) i t * (1 : Square n) j t)]
    by_cases h : i=j
    · subst j; simp [Matrix.one_apply,eq_comm (a := i),v]
    · have Z t : (1 : Square n) i t * (1 : Square n) j t=0 := by
        simp only [Matrix.one_apply]; split <;> split <;> simp_all
      simp [Z,h]
  rw [← comp,minorSum_mul_comm,← Matrix.mul_assoc,proj]
  unfold minorSum
  apply sum_congr rfl
  intro S hS
  rw [minor_diagonal_mul]
  by_cases hs : S⊆J
  · have P : (∏ i ∈ S,v i) = 1 := Finset.prod_eq_one (fun i hi => by simp [v,hs hi])
    rw [P,one_mul,if_pos hs]
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hs
    have P : (∏ i ∈ S,v i) = 0 := Finset.prod_eq_zero hi (by simp [v,hj])
    rw [P,zero_mul,if_neg hs]

private theorem spectral_minor_sum {n : ℕ} (ev : Fin n → ℝ) (O : Square n)
    (ho : Orthogonal O) (m : ℕ) :
    minorSum m (orientation ev O) = elementary ev m := by
  rw [orientation,minorSum_mul_comm,← Matrix.mul_assoc,show Oᵀ*O=1 from ho,one_mul]
  have E : ((univ : Finset (Finset (Fin n))).filter (fun J => J.card=m)) =
      (univ : Finset (Fin n)).powersetCard m := by ext J; simp [mem_powersetCard]
  rw [minorSum,E,elementary]
  apply sum_congr rfl
  intro J _
  have HH := minor_diagonal_mul ev (1 : Square n) J
  have hI : (1 : Square n).submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n) = 1 := by
    ext i j; simp [Matrix.one_apply]
  simpa [minor,hI] using HH

private theorem average_inverse_blocks {n k : ℕ} (hk : k<n) (A : Square n) (hA : A.PosDef) :
    (∑ J : Finset (Fin n) with J.card=n-k, minor A J * (principal A J)⁻¹.trace) =
    (k+1:ℝ)*minorSum (n-k-1) A := by
  classical
  calc
    _ = ∑ J : Finset (Fin n) with J.card=n-k, ∑ S : Finset (Fin n) with S.card=n-k-1,
        if S⊆J then minor A S else 0 := by
      apply sum_congr rfl
      intro J hj
      have hJ := (mem_filter.mp hj).2
      have hm : Fintype.card J=n-k := by simp [hJ]
      have ht := minor_trace (principal A J) (by rw [hm]; omega)
        (hA.submatrix (Subtype.val_injective (p := fun i => i∈J))).det_pos.ne'
      rw [hm,minor_restrict] at ht
      exact ht.symm
    _ = _ := by
      rw [sum_comm,minorSum,mul_sum]
      apply sum_congr rfl
      intro S hS
      have hcard := (mem_filter.mp hS).2
      have H := extension_sum S (show S.card+1=n-k by omega) (fun _ => (1:ℝ))
      have hc : Sᶜ.card=k+1 := by rw [card_compl,Fintype.card_fin,hcard]; omega
      have HH : (∑ J : Finset (Fin n) with J.card=n-k, if S⊆J then (1:ℝ) else 0) = (k+1:ℝ) := by
        simpa only [prod_const_one,one_mul,sum_const,nsmul_eq_mul,mul_one,hc,Nat.cast_add,Nat.cast_one] using H
      rw [← HH,Finset.sum_mul]
      apply sum_congr rfl
      intro J _
      by_cases h : S⊆J <;> simp [h]

/-- The physical optimal subset residual never exceeds the spectral volume mean. -/
theorem x_le_volume_mean {n k : ℕ} (hk : k<n) (ev : Fin n → ℝ) (he : ∀ i,0<ev i) :
    x ev k ≤ y ev k := by
  classical
  unfold x
  apply csSup_le
  · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
  rintro _ ⟨O,ho,rfl⟩
  let K := orientation ev O
  let A := K⁻¹
  have ha : A.PosDef := (VolumePaper.PairTail.orientation_posDef ev he O ho).inv
  have hp : (∏ i, ev i)≠0 := prod_ne_zero_iff.mpr (fun i _ => (he i).ne')
  have sp (m : ℕ) (hm : m≤n) : minorSum m A=elementary ev (n-m)/(∏ i,ev i) := by
    change minorSum m (orientation ev O)⁻¹ = _
    rw [inverse_orientation O ho ev (fun i => (he i).ne'),spectral_minor_sum _ _ ho,
      elementary_reciprocal hm _ (fun i => (he i).ne')]
  have den : 0 < elementary ev k := by
    apply sum_pos (fun J _ => prod_pos (fun i _ => he i))
    exact powersetCard_nonempty.mpr (by simpa using hk.le)
  have eq : (k+1:ℝ)*minorSum (n-k-1) A = y ev k*minorSum (n-k) A := by
    rw [sp _ (by omega),sp _ (by omega),show n-(n-k-1)=k+1 by omega,show n-(n-k)=k by omega,y]
    field_simp
  obtain ⟨I,hI,hcost⟩ : ∃ I : Finset (Fin n), I.card=k ∧ residual K I ≤ y ev k := by
    by_contra! bad
    have HH : ∀ J : Finset (Fin n), J.card=n-k → y ev k*minor A J <
        minor A J*(principal A J)⁻¹.trace := by
      intro J hJ
      have hJ' : Jᶜ.card=k := by rw [card_compl,Fintype.card_fin,hJ]; omega
      have hcost := bad Jᶜ hJ'
      change y ev k < (principal A Jᶜᶜ)⁻¹.trace at hcost
      rw [compl_compl] at hcost
      rw [mul_comm (y ev k)]
      exact mul_lt_mul_of_pos_left hcost (ha.submatrix (Subtype.val_injective (p := fun i => i∈J))).det_pos
    have hnon : ((univ : Finset (Finset (Fin n))).filter fun J => J.card=n-k).Nonempty := by
      obtain ⟨J,hJ⟩ := powersetCard_nonempty.mpr (show n-k≤(univ : Finset (Fin n)).card by simp)
      exact ⟨J,mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp hJ).2⟩⟩
    have strict := sum_lt_sum_of_nonempty hnon (fun J hJ => HH J (mem_filter.mp hJ).2)
    rw [← mul_sum,average_inverse_blocks hk A ha,eq] at strict
    exact (lt_irrefl _ strict)
  apply le_trans (b := residual K I) _ hcost
  apply csInf_le
  · apply (Set.finite_range (residual K)).bddBelow.mono
    rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩
  · exact ⟨I,hI,rfl⟩

#print axioms x_le_volume_mean
end
end VolumePaper.Diffuse
