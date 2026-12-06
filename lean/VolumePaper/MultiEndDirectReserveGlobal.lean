import VolumePaper.MultiEndDirectReserve

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Embed the reserve estimator bound into the total spectral head error.
Any unused observations have zero reserve loading, while uncounted
eigenmodes have nonnegative contributions. -/
theorem global_direct_reserve_error {p n : ℕ} (F H : Fin p ↪ Fin n)
    (v : Fin n → ℝ) (hv : ∀ z, 0<v z) (O : Square n) (Q : Square p)
    (hQ : Orthogonal Q)
    (matchBlock : ∀ i j, O (F i) (H j)=Q i j)
    (other : ∀ x, x ∉ Set.range F → ∀ j, O x (H j)=0)
    (I : Finset (Fin n)) (miss : ∃ j, F j ∉ I) (d : ℝ)
    (hdiag : ∀ j, d ≤ ((orientation (fun z => v (H z)) Q)⁻¹ j j)⁻¹)
    (C : Matrix (Fin n) I ℝ) :
    d ≤ ∑ j : Fin p, ∑ z : Fin n, v z *
      ((if H j=z then 1 else 0) - ∑ x : I, C (H j) x * O x.val z)^2 := by
  classical
  let J : Finset (Fin p) := univ.filter (fun i => F i ∈ I)
  let e : J ↪ I :=
    ⟨fun x => ⟨F x.val,(mem_filter.mp x.property).2⟩,
      fun x y h => Subtype.ext (F.injective (congrArg Subtype.val h))⟩
  let D : Matrix (Fin p) J ℝ := fun j x => C (H j) (e x)
  obtain ⟨j,hj⟩ := miss
  have hj' : j ∉ J := by simpa [J] using hj
  have bound := missing_reserve_estimator_cost (fun z => v (H z)) (fun _ => hv _)
    Q hQ J j hj' d (hdiag j) D
  let R := (inclusion J)ᵀ
  let E : Square p := 1-D*(R*Q)
  have localRows : R*Q = Q.submatrix Subtype.val id := by
    have hR : R = (1:Square p).submatrix Subtype.val id := by
      simp [R,inclusion,transpose_submatrix]
    rw [hR]
    change (1:Square p).submatrix Subtype.val (Equiv.refl _) * Q = _
    rw [one_submatrix_mul]
    rfl
  have obs (j z : Fin p) : (D*(R*Q)) j z = ∑ x : I, C (H j) x * O x.val (H z) := by
    rw [localRows,Matrix.mul_apply]
    have f (x : I) (hx : x ∉ univ.map e) : x.val ∉ Set.range F := by
      rintro ⟨i,hi⟩
      have hiJ : i ∈ J := mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact x.property⟩
      exact hx (mem_map.mpr ⟨⟨i,hiJ⟩,mem_univ _,Subtype.ext hi⟩)
    calc
      _ = ∑ x ∈ univ.map e, C (H j) x * O x.val (H z) := by
        rw [sum_map]
        exact sum_congr rfl (fun x _ => by
          change C (H j) (e x) * Q x.val z = C (H j) (e x) * O (F x.val) (H z)
          rw [matchBlock])
      _ = _ := sum_subset (subset_univ _) (fun x _ hx => by rw [other _ (f x hx),mul_zero])
  have entry (j z : Fin p) : E j z =
      (if H j=H z then 1 else 0) - ∑ x : I,C (H j) x * O x.val (H z) := by
    simp [E,Matrix.one_apply,obs,H.injective.eq_iff]
  have tr : (E*diagonal (fun z => v (H z))*Eᵀ).trace =
      ∑ j : Fin p, ∑ z : Fin p, v (H z)* (E j z)^2 := by
    unfold Matrix.trace
    apply sum_congr rfl
    intro j _
    change (∑ z, (E*diagonal (fun z => v (H z))) j z * E j z) = _
    simp only [Matrix.mul_diagonal]
    apply sum_congr rfl
    intro z _
    ring
  change d ≤ (E*diagonal (fun z => v (H z))*Eᵀ).trace at bound
  rw [tr] at bound
  apply bound.trans
  apply sum_le_sum
  intro j _
  simp only [entry]
  let f (z : Fin n) := v z*((if H j=z then 1 else 0) - ∑ x : I,C (H j) x*O x.val z)^2
  change (∑ x, f (H x)) ≤ ∑ z, f z
  calc
    _ = ∑ z ∈ univ.map H, f z := (sum_map univ H f).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ =>
      mul_nonneg (hv z).le (sq_nonneg _))

#print axioms global_direct_reserve_error

/-- Observing every reserve row leaves at most the complementary
budget for active physical labels. -/
theorem reserve_active_card {n p k : ℕ} (act I : Finset (Fin n))
    (F : Fin p ↪ Fin n) (hF : ∀ j,F j∉act) (hI : I.card=k)
    (complete : ∀ j, F j∈I) :
    ((univ : Finset I).filter (fun x => x.val∈act)).card+p≤k := by
  let A := (univ : Finset I).filter (fun x => x.val∈act)
  let e : Fin p ↪ I := ⟨fun j => ⟨F j,complete j⟩,
    fun i j h => F.injective (congrArg Subtype.val h)⟩
  let B := univ.map e
  have hB : B.card=p := by simp [B]
  have hDis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact hF j (mem_filter.mp hx).2
  have hc := card_le_card (subset_univ (A∪B))
  rw [card_union_of_disjoint hDis, hB, card_univ, Fintype.card_coe, hI] at hc
  exact hc

#print axioms reserve_active_card
end VolumePaper.MultiEnd
