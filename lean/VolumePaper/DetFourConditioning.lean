import VolumePaper.DetFourQuadratics
import VolumePaper.DetFourScaling

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

def attachSite {n : ℕ} (i : Fin (n+1)) (H : Labels n) : Labels (n+1) :=
  insert i (H.map i.succAboveEmb)

private theorem notMem_mapped {n : ℕ} (i : Fin (n+1)) (H : Labels n) : i ∉ H.map i.succAboveEmb := by
  rintro h
  obtain ⟨j,_,he⟩ := mem_map.mp h
  exact Fin.succAbove_ne _ _ he

@[simp] theorem mem_attach_self {n : ℕ} (i : Fin (n+1)) (H : Labels n) : i ∈ attachSite i H :=
  mem_insert_self _ _

@[simp] theorem mem_attach_succ {n : ℕ} (i : Fin (n+1)) (H : Labels n) (j : Fin n) :
    i.succAbove j ∈ attachSite i H ↔ j ∈ H := by
  change i.succAboveEmb j ∈ insert i (H.map i.succAboveEmb) ↔ _
  rw [mem_insert,Finset.mem_map']
  simp [Fin.succAbove_ne]

@[simp] theorem card_attach {n : ℕ} (i : Fin (n+1)) (H : Labels n) :
    (attachSite i H).card = H.card+1 := by simp [attachSite,card_insert_of_notMem (notMem_mapped _ _)]

private theorem sum_site {n d : ℕ} (i : Fin (n+1)) (g : Labels (n+1) → ℝ) :
    (∑ J ∈ layer (n+1) (d+1), if i ∈ J then g J else 0) =
      ∑ H ∈ layer n d, g (attachSite i H) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun H _ => attachSite i H)
  · intro H hH
    simp [mem_layer.mp hH]
  · intro H _ K _ he
    ext j
    rw [←mem_attach_succ i H j,←mem_attach_succ i K j,he]
  · intro J hJ
    obtain ⟨hc,hi⟩ := mem_filter.mp hJ
    let H := univ.filter (fun j : Fin n => i.succAbove j ∈ J)
    have he : attachSite i H = J := by
      ext j
      by_cases hj : j = i
      · subst j; simp [hi]
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        simp [H]
    exact ⟨H, mem_layer.mpr (by have ht := card_attach i H; rw [he,mem_layer.mp hc] at ht; omega), he⟩
  · intros; rfl

theorem site_energy_eq {n d : ℕ} (p : Labels (n+1) → ℝ) (i : Fin (n+1)) :
    siteEnergy (d+1) p i = energy d (p ∘ attachSite i) :=
  sum_site i (fun J => p J ^ 2)

private theorem attach_insert {n : ℕ} (i : Fin (n+1)) (j : Fin n) (H : Labels n) :
    attachSite i (insert j H) = insert (i.succAbove j) (attachSite i H) := by
  simp [attachSite,insert_comm]

theorem tail_contract {n : ℕ} (p : Labels (n+1) → ℝ) (f : Fin (n+1) → ℝ)
    (i : Fin (n+1)) (H : Labels n) :
    contract p f (attachSite i H) = contract (p ∘ attachSite i) (f ∘ i.succAbove) H := by
  unfold contract
  rw [Fin.sum_univ_succAbove _ i]
  simp only [flatten,mem_attach_self,if_true,mul_zero,zero_add,mem_attach_succ,Function.comp_apply,
    attach_insert]

theorem site_tail_eq {n d : ℕ} (hd : 0<d) (p : Labels (n+1) → ℝ)
    (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    siteTail (d+1) p f i = rayNumerator d (p ∘ attachSite i) (f ∘ i.succAbove) := by
  unfold siteTail rayNumerator
  rw [show d+1-1 = (d-1)+1 by omega,sum_site]
  simp_rw [tail_contract]

private def insertEnumeration {n d : ℕ} (H : Labels n) {i : Fin n} (hi : i ∉ H) (e : Fin d ≃ H) :
    Fin (d+1) ≃ (insert i H : Labels n) :=
  (finSuccEquiv d).trans ((Equiv.optionCongr e).trans (subtypeInsertEquivOption hi).symm)

private theorem mass_insert {n d : ℕ} (X : RMat n (d+1)) (H : Labels n) (i : Fin n)
    (hi : i ∉ H) (e : Fin d ≃ H) :
    mass X (insert i H) = Matrix.det (Fin.cons (X i) (fun j => X (e j)) : Square (d+1)) ^ 2 := by
  rw [mass_enum X _ (insertEnumeration H hi e)]
  have he : (rows X (insert i H)).submatrix (insertEnumeration H hi e) id =
      (Fin.cons (X i) (fun j => X (e j)) : Square (d+1)) := by
    ext j l
    cases j using Fin.cases with
    | zero => simp [rows,insertEnumeration,subtypeInsertEquivOption]
    | succ j => simp [rows,insertEnumeration,subtypeInsertEquivOption]
  rw [he]

private def mapEnumeration {n d : ℕ} (H : Labels n) (i : Fin (n+1)) (e : Fin d ≃ H) :
    Fin d ≃ H.map i.succAboveEmb := e.trans (Equiv.ofBijective
      (fun x : H => (⟨i.succAboveEmb x,mem_map.mpr ⟨x,x.2,rfl⟩⟩ : H.map i.succAboveEmb))
      ⟨fun _ _ h => Subtype.ext (i.succAboveEmb.injective (congrArg Subtype.val h)),by
        rintro ⟨y,hy⟩
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact ⟨⟨x,hx⟩,rfl⟩⟩)

private theorem pivot_coordinates {n d : ℕ} (X : RMat n (d+1)) (i : Fin n)
    (J : Labels n) (hJ : J.card=d+1) (hi : i ∈ J) (hn : mass X J ≠ 0) :
    ∃ T : Square (d+1), T.det ≠ 0 ∧ ∀ j, (X*T) i j = (1 : Square (d+1)) 0 j := by
  let H := J.erase i
  have hr : H.card=d := by simp [H,card_erase_of_mem hi,hJ]
  let e : Fin d ≃ H := Fintype.equivOfCardEq (by simp [hr])
  let A : Square (d+1) := Fin.cons (X i) (fun j => X (e j))
  have hm : mass X J = A.det^2 := by
    simpa [H,A,insert_erase hi] using mass_insert X H i (notMem_erase _ _) e
  have hu : A.det ≠ 0 := by intro h; simp [hm,h] at hn
  refine ⟨A⁻¹,by simp [hu],fun j => ?_⟩
  change (A*A⁻¹) 0 j = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu)]

private theorem pivot_minor {n d : ℕ} (V : RMat (n+1) (d+1)) (i : Fin (n+1))
    (hrow : ∀ l, V i l=(1:Square (d+1)) 0 l) (H : Labels n) (hH : H.card=d) :
    mass V (attachSite i H) = mass (V.submatrix i.succAbove Fin.succ) H := by
  let e : Fin d ≃ H := Fintype.equivOfCardEq (by simp [hH])
  let z := mapEnumeration H i e
  let A : Square (d+1) := Fin.cons (V i) (fun j => V (z j))
  rw [attachSite,mass_insert V _ i (notMem_mapped _ _) z,mass_enum _ _ e]
  change A.det ^ 2 = _
  congr 1
  rw [det_succ_row_zero,sum_eq_single 0]
  · simp only [Fin.val_zero,pow_zero,one_mul]
    have h0 : A 0 0 = 1 := by simp [A,hrow]
    rw [h0,one_mul]
    rfl
  · intro j _ hj
    have hj' : A 0 j=0 := by simp [A,hrow,Ne.symm hj]
    simp [hj']
  · simp

/-- A positive determinant slice is precisely a lower-rank physical
determinant tensor on the remaining labels, up to a common positive factor. -/
theorem physical_slice {n d : ℕ} (X : RMat (n+1) (d+1)) (i : Fin (n+1))
    (hp : 0 < siteEnergy (d+1) (mass X) i) :
    ∃ (Y : RMat n d) (c : ℝ), 0<c ∧ ∀ H ∈ layer n d,
      mass Y H = c * mass X (attachSite i H) := by
  have hsome : ∃ J ∈ layer (n+1) (d+1), i ∈ J ∧ mass X J ≠ 0 := by
    by_contra! h
    have hz : siteEnergy (d+1) (mass X) i = 0 := by
      unfold siteEnergy
      apply sum_eq_zero
      intro J hJ
      by_cases hi : i ∈ J <;> simp [hi,h J hJ]
    linarith
  obtain ⟨J,hJ,hi,hn⟩ := hsome
  obtain ⟨T,hT,hr⟩ := pivot_coordinates X i J (mem_layer.mp hJ) hi hn
  refine ⟨(X*T).submatrix i.succAbove Fin.succ,T.det^2,sq_pos_of_ne_zero hT,?_⟩
  intro H hH
  rw [←pivot_minor (X*T) i hr H (mem_layer.mp hH),mass_mul_right _ _ _ (by simp [mem_layer.mp hH]),mul_comm]

end
end VolumePaper.DetFour

