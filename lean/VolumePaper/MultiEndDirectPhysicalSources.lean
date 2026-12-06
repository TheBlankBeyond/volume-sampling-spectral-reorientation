import VolumePaper.MultiEndErrors

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- Squared reconstruction loss on a list of physical noise eigenaxes. -/
noncomputable def directNoiseFactor {n f : ℕ} (O : Square n) (I : Finset (Fin n)) (j : Fin f→Fin n)
    (w : Fin f→ℝ) : Matrix I (Fin f) ℝ := fun a k=>O a.val (j k)*sqrt (w k)

def directHS {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : ℝ := (A*Aᵀ).trace

theorem direct_hs_eq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    directHS A=∑i,∑j,(A i j)^2 := by simp [directHS,Matrix.trace,Matrix.mul_apply,pow_two]

theorem direct_noise_factor_loss {n r f : ℕ} (O : Square n) (I : Finset (Fin n))
    (j : Fin f→Fin n) (w : Fin f→ℝ) (nz : ∀k,0≤w k) (C : Matrix (Fin r) I ℝ) :
    directHS (C*directNoiseFactor O I j w)=∑i,∑k,w k*(∑a : I,C i a*O a.val (j k))^2 := by
  rw [direct_hs_eq]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro k _
  have eq : (C*directNoiseFactor O I j w) i k=(∑a : I,C i a*O a.val (j k))*sqrt (w k) := by
    simp only [Matrix.mul_apply,directNoiseFactor,sum_mul,mul_assoc]
  rw [eq,mul_pow,sq_sqrt (nz k),mul_comm]

/-- One common estimator for the actual prescribed spectrum supplies both
the bridge and subtype comparison. Every discarded eigenaxis has nonnegative
loss and the positive original covariance supplies the estimator. -/
theorem direct_physical_head_sources {n r b z y : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (O : Square n) (ort : Orthogonal O) (I : Finset (Fin n))
    (axes : Fin r ⊕ (Fin b ⊕ (Fin z ⊕ Fin y)) ↪ Fin n)
    (wB : Fin b→ℝ) (wC : Fin z→ℝ) (wD : Fin y→ℝ)
    (Bp : ∀i,0≤wB i) (Cp : ∀i,0≤wC i) (Dp : ∀i,0≤wD i) (L : ℝ)
    (head : ∀j,2*L≤v (axes (.inl j)))
    (bb : ∀j,wB j≤v (axes (.inr (.inl j)))) (cc : ∀j,wC j≤v (axes (.inr (.inr (.inl j)))))
    (dd : ∀j,wD j≤v (axes (.inr (.inr (.inr j))))) :
    let headId := fun j : Fin r => axes (.inl j)
    let R := O.submatrix (fun i:I=>i.val) headId
    let B := directNoiseFactor O I (fun j=>axes (.inr (.inl j))) wB
    let X := directNoiseFactor O I (fun j=>axes (.inr (.inr (.inl j)))) wC
    let Y := directNoiseFactor O I (fun j=>axes (.inr (.inr (.inr j)))) wD
    ∃C : Matrix (Fin r) I ℝ,2*L*directHS (1-C*R)+directHS (C*B)+directHS (C*X)+directHS (C*Y)
      ≤residual (orientation v O) I := by
  classical
  obtain ⟨A,hh⟩ := physical_row_errors v vp O ort I
  have residualEq := (physical_explained_diagonal v vp O ort I).2.2
  let key (j : Fin r) := axes (.inl j)
  let C : Matrix (Fin r) I ℝ := fun j a=>A (key j) a
  let err (j k : Fin n) := ((if j=k then 1 else 0)-∑a:I,A j a*O a.val k)^2
  have nz (j k) : 0≤v k*err j k := mul_nonneg (vp k).le (sq_nonneg _)
  let hmap := (Function.Embedding.inl (β:=Fin b ⊕ (Fin z⊕Fin y))).trans axes
  have all : (∑j : Fin r,∑k,v k*err (key j) k)≤residual (orientation v O) I := by
    rw [residualEq]
    simp_rw [hh]
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun j=>∑k,v k*err j k)
      (subset_univ (univ.map hmap)) (fun i _ _=>sum_nonneg (fun j _=>nz i j))
    simpa only [sum_map] using h
  refine ⟨C,le_trans ?_ all⟩
  rw [direct_noise_factor_loss _ _ _ _ Bp,direct_noise_factor_loss _ _ _ _ Cp,
    direct_noise_factor_loss _ _ _ _ Dp,direct_hs_eq,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum;intro j _
  have subset := sum_le_sum_of_subset_of_nonneg (f:=fun k=>v k*err (key j) k)
    (subset_univ (univ.map axes)) (fun k _ _=>nz _ k)
  rw [sum_map,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type] at subset
  apply le_trans _ subset
  have headErr (k : Fin r) : (((1 : Square r)-C*O.submatrix (fun a:I=>a.val) key) j k)^2=err (key j) (axes (.inl k)) := by
    simp [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,C,err,key,axes.injective.eq_iff]
  have other (k : Fin b ⊕ (Fin z⊕Fin y)) : err (key j) (axes (.inr k))=
      (∑a : I,C j a*O a.val (axes (.inr k)))^2 := by
    simp [err,key,C,axes.injective.eq_iff]
  rw [mul_sum]
  have sB := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_right (bb k) (sq_nonneg (∑a:I,C j a*O a.val (axes (.inr (.inl k))))))
  have sC := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_right (cc k) (sq_nonneg (∑a:I,C j a*O a.val (axes (.inr (.inr (.inl k)))))))
  have sD := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_right (dd k) (sq_nonneg (∑a:I,C j a*O a.val (axes (.inr (.inr (.inr k)))))))
  simp_rw [other]
  have h' := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_right (head k) (sq_nonneg (((1 : Square r)-C*O.submatrix (fun a:I=>a.val) key) j k)))
  simp_rw [←headErr]
  linarith only [h',sB,sC,sD]

end VolumePaper.MultiEnd


