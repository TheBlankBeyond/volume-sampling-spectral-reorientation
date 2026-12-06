import VolumePaper.MultiEndDirectRowPairing
import VolumePaper.MultiEndDirectRawLabels

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem direct_pairing_fixed_rank {N r q L : ℕ} (lp : 0<L) (fit : L≤q)
    (e : Fin r ↪ Fin N) (f : Fin q ↪ Fin N) (w : Fin q→ℝ)
    {u c δ H : ℝ} (up : 0<u) (cp : 0<c) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤c) (mass : 0<∑i,w i)
    (rank : (L:ℝ)*u⁻¹≤(δ/2)*H) (O : RealOrthogonal q) :
    let A (U : RMat N r) := directRowResolvent N u ((U.submatrix f id)ᵀ*O.val)
    ENNReal.ofReal (δ/4)*haarFrame N r e {U | H≤(A U).trace ∧
      weightedGram w (A U)≤((1-δ)*(∑i,w i)/q)*(A U).trace}≤
      (q.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))) := by
  obtain ⟨s,eq⟩ : ∃s,q=s+L := ⟨q-L,(Nat.sub_add_cancel fit).symm⟩
  subst q
  exact direct_row_pairing_bound lp e f w up cp dp ds wn wc mass rank O

/-- All pattern-specific covariances are protected by one physical Haar
frame. The same draw protects every unweighted bridge row test as well. -/
theorem direct_simultaneous_rows {ι : Type*} [Fintype ι] {N r q₀ L : ℕ} (np : 0<N)
    (e : Fin r ↪ Fin N) (q : ι→ℕ) (f : ∀j,Fin (q j) ↪ Fin N)
    (O : ∀j,RealOrthogonal (q j)) (w : ∀j,Fin (q j)→ℝ) (lp : 0<L)
    (fit : ∀j,L≤q j) (room : ∀j,q₀≤q j)
    {u c δ H : ℝ} (up : 0<u) (cp : 0<c) (dp : 0<δ) (ds : δ<1)
    (wn : ∀j i,0≤w j i) (wc : ∀j i,w j i≤c) (mass : ∀j,0<∑i,w j i)
    (rank : (L:ℝ)*u⁻¹≤(δ/2)*H)
    (budget : ENNReal.ofReal (δ/4)*haarFrame N r e (someHaarMinor (q:=q₀) u H)+
      (∑j,(Nat.choose (q j) L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w j i))))
      <ENNReal.ofReal (δ/4)) :
    ∃U : RMat N r,Parseval U ∧ U∉someHaarMinor (q:=q₀) u H ∧
      ∀j, ((1-δ)*(∑i,w j i)/(q j:ℝ))*H <
        weightedGram (w j) (directRowResolvent N u ((U.submatrix (f j) id)ᵀ*(O j).val)) := by
  classical
  let μ := haarFrame N r e
  let p := ENNReal.ofReal (δ/4)
  let G := someHaarMinor (N:=N) (r:=r) (q:=q₀) u H
  let A (j : ι) (U : RMat N r) := directRowResolvent N u ((U.submatrix (f j) id)ᵀ*(O j).val)
  let K (j : ι) := {x : RMat N r | H≤(A j x).trace ∧
    weightedGram (w j) (A j x)≤((1-δ)*(∑i,w j i)/q j)*(A j x).trace}
  have h (j) := direct_pairing_fixed_rank lp (fit j) e (f j) (w j) up cp dp ds (wn j) (wc j) (mass j) rank (O j)
  have prob : p*μ (G∪⋃j,K j)<p := by
    apply lt_of_le_of_lt _ budget
    calc _ ≤ p*(μ G+μ (⋃j,K j)) := mul_le_mul_left' (measure_union_le _ _) _
         _ ≤ p*(μ G+∑'j,μ (K j)) := mul_le_mul_left' (add_le_add le_rfl (measure_iUnion_le K)) _
         _ ≤ _ := by rw [mul_add,tsum_fintype,mul_sum]; exact add_le_add le_rfl (sum_le_sum (fun j _=>h j))
  obtain ⟨U,pu,safe⟩ : ∃U : RMat N r,Parseval U ∧ U∉G∪⋃j,K j := by
    by_contra! no
    let allbad : Set (RMat N r) := G∪⋃j,K j
    have sub : Set.univ≤ᵐ[μ] allbad := by
      filter_upwards [haar_frame_parseval e] with U pu; exact fun _=>no U pu
    have all : 1≤μ (G∪⋃j,K j) := by simpa using measure_mono_ae sub
    exact (not_lt_of_ge (by simpa using mul_le_mul_left' all p)) prob
  have raw : U∉G := fun h=>safe (Or.inl h)
  refine ⟨U,pu,raw,?_⟩
  intro j
  let R := U.submatrix (f j) id
  have trace : H<(A j U).trace := by
    have pass := direct_raw_labels np (room j) U (f j) up raw
    change H<(directRowResolvent N u (Rᵀ*(O j).val)).trace
    rw [direct_resolvent_conjugation,Matrix.trace_mul_cycle,show (O j).val*(O j).valᵀ=1 from (O j).property.2,Matrix.one_mul]
    simpa [directRowResolvent,R] using pass
  have guard : U∉K j := fun hh=>safe (Or.inr (Set.mem_iUnion.mpr ⟨j,hh⟩))
  have high := lt_of_not_ge (fun low=>guard ⟨trace.le,low⟩)
  exact (mul_le_mul_of_nonneg_left trace.le (div_nonneg (mul_nonneg (sub_pos.mpr ds).le (mass j).le)
    (Nat.cast_nonneg _))).trans_lt high

#print axioms direct_simultaneous_rows
end VolumePaper.MultiEnd
