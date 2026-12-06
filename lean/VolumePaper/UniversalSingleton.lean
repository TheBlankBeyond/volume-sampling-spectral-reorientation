import VolumePaper.UniversalEndpoints

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

private theorem elementary_pairs_sum {n : ℕ} (ev : Fin n → ℝ) (S : Finset (Fin n)) :
    2*(∑ I ∈ S.powersetCard 2, ∏ i ∈ I, ev i) =
      (∑ i ∈ S, ev i)^2 - ∑ i ∈ S, (ev i)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [show (∅ : Finset (Fin n)).powersetCard 2 = ∅ from powersetCard_eq_empty.mpr (by simp)]
  | @insert x S hx ih =>
    rw [show 2=1+1 by rfl, powersetCard_succ_insert hx, sum_union]
    · have hinj : Set.InjOn (fun J : Finset (Fin n) => insert x J) (S.powersetCard 1 : Set (Finset (Fin n))) := by
        intro J hJ L hL eq
        have hJ' : x∉J := fun h => hx ((mem_powersetCard.mp hJ).1 h)
        have hL' : x∉L := fun h => hx ((mem_powersetCard.mp hL).1 h)
        simpa [hJ',hL'] using congrArg (fun H : Finset (Fin n) => H.erase x) eq
      rw [sum_image hinj]
      have him : (∑ I ∈ S.powersetCard 1, ∏ i ∈ insert x I, ev i) =
          ev x * ∑ i ∈ S, ev i := by
        rw [powersetCard_one, sum_map, mul_sum]
        apply sum_congr rfl
        intro i hi
        have hxi : x ≠ i := fun h => hx (h.symm ▸ hi)
        simp [hxi]
      rw [him,sum_insert hx,sum_insert hx]
      norm_num at *
      nlinarith only [ih]
    · refine disjoint_left.mpr ?_
      rintro J hJ hJ'
      obtain ⟨L,_,rfl⟩ := mem_image.mp hJ'
      exact hx ((mem_powersetCard.mp hJ).1 (mem_insert_self _ _))

theorem universal_y_singleton {n : ℕ} (ev : Fin n → ℝ) (hs : (∑ i, ev i) ≠ 0) :
    y ev 1 = (∑ i, ev i) - (∑ i, (ev i)^2)/(∑ i, ev i) := by
  have hh := elementary_pairs_sum ev univ
  change 2 * elementary ev 2 = _ at hh
  rw [y,universal_elementary_one]
  norm_num
  rw [hh]
  field_simp

/-- Schur-complement trace after selecting the labeled coordinate i. -/
theorem universal_residual_singleton {n : ℕ} (K : Square n) (hk : K.PosDef) (i : Fin n) :
    residual K {i} = K.trace - (K*K) i i / K i i := by
  classical
  let J : Finset (Fin n) := {i}
  let p : J := ⟨i,by simp [J]⟩
  have hval (q : J) : q.val = i := Finset.mem_singleton.mp q.property
  letI : Unique J := ⟨⟨p⟩,fun q => Subtype.ext (hval q)⟩
  have he : principal K J = diagonal (fun _ : J => K i i) := by
    ext r q
    rw [Subsingleton.elim r q,diagonal_apply_eq]
    simp [principal,hval]
  change residual K J = _
  rw [← schur_trace_eq_residual K hk J,trace_sub,trace_mul_cycle,Matrix.inv_subsingleton]
  congr 1
  simp [Matrix.trace, Matrix.mul_diagonal, Matrix.mul_apply, Matrix.diag, principal, hval, div_eq_mul_inv, Ring.inverse_eq_inv]

private theorem orientation_square {n : ℕ} (v : Fin n → ℝ) (O : Square n) (ho : Orthogonal O) :
    orientation v O * orientation v O = orientation (fun i => (v i)^2) O := by
  have eq : (fun i => v i * v i) = (fun i => v i ^ 2) := by funext i; ring
  unfold orientation
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc O.transpose O,show O.transpose*O=1 from ho,Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal v),diagonal_mul_diagonal,eq]

private theorem pivot_deviation {n : ℕ} (ev : Fin n → ℝ) (O : Square n) (ho : Orthogonal O)
    (a : ℝ) (i : Fin n) :
    orientation (fun j => (ev j)^2-a*ev j) O i i =
    (orientation ev O * orientation ev O) i i - a*orientation ev O i i := by
  rw [orientation_square _ _ ho]
  simp only [pairtail_orient_entry,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Endpoint ratio for selecting one coordinate on any strictly positive
real spectrum of dimension at least two. -/
theorem universal_singleton {n : ℕ} (hn : 2 ≤ n) (ev : Fin n → ℝ)
    (he : ∀ i, 0 < ev i) : rho ev 1 = 1 := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let a := (∑ i, (ev i)^2)/(∑ i, ev i)
  let d := fun i => (ev i)^2-a*ev i
  have hs : 0 < ∑ i, ev i := sum_pos (fun i _ => he i) univ_nonempty
  have hd : (∑ i, d i) = 0 := by
    dsimp only [d]
    rw [sum_sub_distrib,←mul_sum,show a*(∑ i, ev i) = _ from div_mul_cancel₀ _ hs.ne',sub_self]
  have hy : y ev 1 = (∑ i, ev i)-a := universal_y_singleton ev hs.ne'
  have hx : x ev 1 = (∑ i, ev i)-a := by
    apply x_of_equalizing_orientation
    · intro O ho
      have ht : (∑ _i : Fin n,(0:ℝ)) ≤ ∑ i, orientation d O i i := by
        change _ ≤ (orientation d O).trace
        rw [universal_trace_orientation _ _ ho,hd]
        simp
      obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le univ_nonempty ht
      have hk := orientation_posDef ev he O ho
      refine ⟨{i},card_singleton _,?_⟩
      rw [universal_residual_singleton _ hk, universal_trace_orientation _ _ ho]
      apply sub_le_sub_left
      apply (le_div_iff₀ hk.diag_pos).mpr
      change 0 ≤ orientation (fun j => ev j ^ 2 - a*ev j) O i i at hi
      rw [pivot_deviation _ _ ho] at hi
      linarith
    · obtain ⟨O,ho,heq⟩ := orientation_constant_diagonal d 0 (by rw [hd,mul_zero])
      refine ⟨O,ho,?_⟩
      intro I hI
      obtain ⟨i,rfl⟩ := card_eq_one.mp hI
      have hk := orientation_posDef ev he O ho
      rw [universal_residual_singleton _ hk,universal_trace_orientation _ _ ho]
      congr 1
      apply (div_eq_iff hk.diag_pos.ne').mpr
      have hi := heq i
      change orientation (fun j => ev j ^ 2 - a*ev j) O i i = 0 at hi
      rw [pivot_deviation _ _ ho] at hi
      linarith
  have hypos : 0 < y ev 1 := by
    unfold y
    apply div_pos
    · apply mul_pos (by norm_num)
      apply Finset.sum_pos (fun I _ => prod_pos fun j _ => he j)
      exact powersetCard_nonempty.mpr (by simpa using hn)
    · simpa [universal_elementary_one] using hs
  rw [rho,hx,←hy,div_self hypos.ne']

#print axioms universal_singleton
end VolumePaper.Model
