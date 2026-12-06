import VolumePaper.MultiEndPlaced
import VolumePaper.MultiEndDirectReserveGlobal
import VolumePaper.MultiEndErrors
import VolumePaper.MultiEndTailAll

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

private theorem sum_selected_heads_le {α : Type} [Fintype α] {k m : ℕ}
    (e : α ↪ Fin (k+m)) (upper : ∀ i,(e i).val<k)
    (err : Fin (k+m) → ℝ) (hn : ∀i,0≤err i) :
    ∑ i,err (e i) ≤ ∑ i : Fin k,err (i.castAdd m) := by
  classical
  let G : α ↪ Fin k := ⟨fun i => ⟨(e i).val,upper i⟩,
    fun a b h => e.injective (Fin.ext (congrArg (fun z : Fin k => z.val) h))⟩
  calc
    _ = ∑ i ∈ univ.map G,err (i.castAdd m) := by rw [sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn _)

/-- Proposition 8.2 (M2). The input equivalence records the finite choices
of pile contrasts, group coordinates, reserve and isolated eigenvalue labels.
Any assignment with the stated pile-mass floor works, including cyclic
assignment in descending order. The orientation and all estimator bounds
are constructed, including when the reserve is empty. -/
theorem direct_comparison {k m h t g l u : ℕ} (hgl : l<g) (ht : 0<t)
    (hth : t≤h) (rk : t*g+l≤k) (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i)
    (hs : Antitone v) (d : Fin (h*g) → ℕ)
    (f : NoiseAxes (h*g) d ⊕ (Fin (k-t*g-l) ⊕ Fin u) ≃ Fin (k+m))
    (top : ∀j : Fin (t*g),
      (f (.inl (.inl (Fin.castLE (Nat.mul_le_mul_right g hth) j)))).val=j.val)
    (reserve : ∀j : Fin (k-t*g-l),(f (.inr (.inl j))).val=t*g+j.val)
    {η : ℝ} (hη : 0<η) (mass : ∀i,η≤∑ a,v (f (.inl (.inr ⟨i,a⟩))))
    (U : RMat h t) (hU : Parseval U) :
    let r := t*g
    let L := v ⟨r-1,by have := Nat.mul_pos ht (by omega : 0<g); dsimp only [r]; omega⟩
    let V := ∑j : Fin (k-r-l),(v ⟨r+j.val,by have := j.isLt; omega⟩)⁻¹
    let score := min L ((g-l:ℕ)*(η*basisCost U/(1+η*basisCost U/L)))
    (∑j : Fin m,if k≤j.val then v (j.natAdd k) else 0) +
      (if k-r-l=0 then score else min ((k-r-l:ℕ)/V) score) ≤ x v k := by
  classical
  let r := t*g
  let p := k-r-l
  have rp : 0<r := Nat.mul_pos ht (by omega)
  let L := v ⟨r-1,by omega⟩
  let V := ∑j : Fin p,(v ⟨r+j.val,by have := j.isLt; dsimp [p,r] at *; omega⟩)⁻¹
  let score := min L ((g-l:ℕ)*(η*basisCost U/(1+η*basisCost U/L)))
  let T := ∑j : Fin m,if k≤j.val then v (j.natAdd k) else 0
  let idx := Fin.castLEEmb (Nat.mul_le_mul_right g hth)
  let F : Fin p ↪ Fin (k+m) := Function.Embedding.inl.trans
    (Function.Embedding.inr.trans (physicalLabels d f).toEmbedding)
  let H : Fin p ↪ Fin (k+m) := Function.Embedding.inl.trans
    (Function.Embedding.inr.trans f.toEmbedding)
  let A : Fin r ↪ Fin (k+m) := idx.trans (Function.Embedding.inl.trans
    (Function.Embedding.inl.trans f.toEmbedding))
  have top' (j : Fin r) : (A j).val=j.val := top j
  have res' (j : Fin p) : (H j).val=r+j.val := reserve j
  have val (j : Fin p) : v (H j)=v ⟨r+j.val,by have := j.isLt; dsimp [p,r] at *; omega⟩ :=
    congrArg v (Fin.ext (res' j))
  have prior (j : Fin r) : L ≤ v (A j) := by
    apply hs
    change (A j).val ≤ r-1
    rw [top']
    have := j.isLt
    omega
  have lift (D : ℝ) (hD : 0<D) (mean : D*V≤p) : T+min D score ≤ x v k := by
    obtain ⟨Q,hQ,hdiag⟩ := harmonic_reserve (p:=p) (u:=0) (fun j => v (H j))
      (fun _ => hv _) D hD (by simpa [val,V] using mean)
    obtain ⟨O,hO,entries,other,outside,blocks⟩ := placed_direct_blocks d f idx v hv U hU
      Q hQ (hv _) hη hgl (by omega) prior mass
    apply x_lower_of_orientation (Nat.le_add_right _ _) v hv O hO
    intro I hi
    obtain ⟨C,per⟩ := physical_row_errors v hv O hO I
    let err (j : Fin (k+m)) := ∑z,v z*((if j=z then 1 else 0)-∑x : I,C j x*O x z)^2
    have hn j : 0≤err j := sum_nonneg (fun z _ => mul_nonneg (hv _).le (sq_nonneg _))
    have bound := physical_tail_plus_head_all v hv hs O hO I hi
    simp only [per] at bound
    change (∑i : Fin k,err (i.castAdd m))+T≤_ at bound
    apply le_trans _ bound
    rw [add_comm T]
    apply add_le_add_left
    by_cases miss : ∃j,F j ∉ I
    · have low := global_direct_reserve_error F H v hv O Q hQ entries other I miss D
        (fun j => by simpa using hdiag j) C
      apply (min_le_left _ _).trans (low.trans _)
      apply sum_selected_heads_le H _ err hn
      intro i
      rw [res']
      have := i.isLt
      dsimp [p,r] at *
      omega
    · push Not at miss
      have count := reserve_active_card (pileCoordinates d f) I F outside hi miss
      have small : ((univ : Finset I).filter (fun x => x.val ∈ pileCoordinates d f)).card≤g*t+l := by
        rw [Nat.mul_comm g t]
        dsimp only [p,r] at count
        omega
      have low := blocks I C small
      apply (min_le_right _ _).trans (low.trans _)
      change (∑ b : Fin g,∑j : Fin t,err (A (finProdFinEquiv (j,b))))≤_
      rw [sum_comm,←Fintype.sum_prod_type (fun p : Fin t × Fin g => err (A (finProdFinEquiv p)))]
      have eq := (@finProdFinEquiv t g).sum_comp (fun j => err (A j))
      rw [eq]
      apply sum_selected_heads_le A _ err hn
      intro i
      rw [top']
      have := i.isLt
      dsimp only [r] at *
      omega
  change T+(if p=0 then score else min ((p:ℝ)/V) score) ≤ x v k
  split_ifs with hp
  · have zz : V=0 := by
      letI : IsEmpty (Fin p) := ⟨fun i => by have := i.isLt; omega⟩
      simp [V]
    have h := lift (1+|score|) (by positivity) (by rw [hp,zz]; simp)
    rwa [min_eq_right (by linarith only [le_abs_self score])] at h
  · have pp : 0<p := Nat.pos_of_ne_zero hp
    let i : Fin p := ⟨0,pp⟩
    have vp : 0<V := sum_pos (fun j _ => inv_pos.mpr (hv _)) ⟨i,mem_univ i⟩
    exact lift _ (div_pos (by exact_mod_cast pp) vp) (by rw [div_mul_cancel₀ _ vp.ne'])

#print axioms direct_comparison
end VolumePaper.MultiEnd
