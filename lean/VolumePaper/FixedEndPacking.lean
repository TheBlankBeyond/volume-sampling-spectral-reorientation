import VolumePaper.UniversalNumerical

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators

/-- Cumulative weight on the first i physical labels, constant beyond n. -/
noncomputable def weightPrefix {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range i, if h : j<n then w ⟨j,h⟩ else 0

/-- Cumulative quota cuts with uniform error one largest atom.
Their differences give a contiguous partition of the prescribed tail
weights. No divisibility or proximity of integer populations is needed. -/
theorem cumulative_quota_cuts {n p : ℕ} (w : Fin n → ℝ) (A : ℝ)
    (hA : 0≤A) (hw : ∀ i,0<w i) (hwA : ∀ i,w i≤A)
    (P : Fin (p+1) → ℝ) (hP : Monotone P)
    (hfirst : P 0=0) (hlast : P (Fin.last p)=weightPrefix w n) :
    ∃ cut : Fin (p+1) → ℕ, Monotone cut ∧ cut 0=0 ∧ cut (Fin.last p)=n ∧
      (∀ i,cut i≤n ∧ 0≤weightPrefix w (cut i)-P i ∧ weightPrefix w (cut i)-P i≤A) ∧
      ∀ i j, |(weightPrefix w (cut j)-weightPrefix w (cut i))-(P j-P i)|≤A := by
  classical
  have step (i : ℕ) : weightPrefix w (i+1) =
      weightPrefix w i + if h : i<n then w ⟨i,h⟩ else 0 := by
    simp [weightPrefix,sum_range_succ]
  have h0 : weightPrefix w 0=0 := by simp [weightPrefix]
  have hm : Monotone (weightPrefix w) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact le_add_of_nonneg_right (by split_ifs <;> simp [(hw _).le])
  have hs (i : ℕ) (hi : i<n) : weightPrefix w i < weightPrefix w (i+1) := by
    rw [step,dif_pos hi]
    exact lt_add_of_pos_right _ (hw _)
  let existsCut (i : Fin (p+1)) : ∃ j : ℕ, P i≤weightPrefix w j :=
    ⟨n,(hP (Fin.le_last i)).trans_eq hlast⟩
  let cut (i : Fin (p+1)) := Nat.find (existsCut i)
  have lc (i) : P i≤weightPrefix w (cut i) := Nat.find_spec (existsCut i)
  have first_le (i) {j : ℕ} (hj : P i≤weightPrefix w j) : cut i≤j :=
    Nat.find_min' (existsCut i) hj
  have inRange (i) : cut i≤n := first_le i ((hP (Fin.le_last i)).trans_eq hlast)
  have p0 (i) : 0≤P i := hfirst ▸ hP (Fin.zero_le i)
  have ce0 : cut 0=0 := Nat.eq_zero_of_le_zero (first_le 0 (by rw [hfirst,h0]))
  have cen : cut (Fin.last p)=n := by
    refine le_antisymm (inRange _) ?_
    by_contra! hh
    have H := (hs _ hh).trans_le (hm (show cut (Fin.last p)+1≤n by omega))
    exact H.not_ge (hlast ▸ lc (Fin.last p))
  have cap (i) : weightPrefix w (cut i)-P i≤A := by
    by_cases hi : cut i=0
    · rw [hi,h0]
      linarith only [hA,p0 i]
    · have hp : cut i-1<n := by have := inRange i; omega
      have no : weightPrefix w (cut i-1)<P i := by
        by_contra! h
        have H := first_le i h
        omega
      have H : weightPrefix w (cut i)=weightPrefix w (cut i-1)+w ⟨cut i-1,hp⟩ := by
        have h := step (cut i-1)
        rw [dif_pos hp] at h
        rwa [show cut i-1+1=cut i by omega] at h
      linarith only [H,no,hwA ⟨cut i-1,hp⟩]
  refine ⟨cut,fun i j hij => first_le i ((hP hij).trans (lc j)),ce0,cen,
    fun i => ⟨inRange i,sub_nonneg.mpr (lc i),cap i⟩,?_⟩
  intro i j
  rw [abs_le]
  constructor <;> linarith only [lc i,lc j,cap i,cap j]

#print axioms cumulative_quota_cuts

/-- Interpreting cumulative cuts as disjoint finite physical labels,
including any zero-length pile. -/
theorem cut_axis_equivalence {p n : ℕ} (cut : Fin (p+1) → ℕ)
    (hc : Monotone cut) (h0 : cut 0=0) (hn : cut (Fin.last p)=n) :
    ∃ e : (Σ i : Fin p, Fin (cut i.succ-cut i.castSucc)) ≃ Fin n,
      ∀ i j, (e ⟨i,j⟩).val=cut i.castSucc+j.val := by
  let f (q : Σ i : Fin p, Fin (cut i.succ-cut i.castSucc)) : Fin n :=
    ⟨cut q.1.castSucc+q.2.val,by
      have hu := q.2.isLt
      have le := (hc (Fin.le_last q.1.succ)).trans_eq hn
      omega⟩
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hab
    have e : cut i.castSucc+a.val=cut j.castSucc+b.val := congrArg Fin.val hab
    have ai := a.isLt
    have bj := b.isLt
    have hI : i=j := by
      by_contra h
      rcases lt_or_gt_of_ne h with lt | gt
      · have hij : (i.succ : Fin (p+1)) ≤ j.castSucc := by change i.val+1 ≤ j.val; exact lt
        have H := hc hij
        omega
      · have hji : (j.succ : Fin (p+1)) ≤ i.castSucc := by change j.val+1 ≤ i.val; exact gt
        have H := hc hji
        omega
    subst j
    congr 1
    exact Fin.ext (by omega)
  have surj : Function.Surjective f := by
    intro x
    let good (i : ℕ) := ∃ h : i ≤ p, x.val < cut ⟨i,by omega⟩
    have hgood : ∃ i,good i := ⟨p,le_rfl,by
      change x.val < cut (Fin.last p)
      rw [hn]
      exact x.isLt⟩
    let j := Nat.find hgood
    obtain ⟨hj,hh⟩ := Nat.find_spec hgood
    have hj0 : 0<j := by
      by_contra! H
      have je : j=0 := by omega
      have val0 : (⟨j,by omega⟩ : Fin (p+1))=0 := Fin.ext je
      rw [val0,h0] at hh
      omega
    let a : Fin p := ⟨j-1,by omega⟩
    have ha1 : a.succ=(⟨j,by omega⟩ : Fin (p+1)) := Fin.ext (by change j-1+1=j; omega)
    have hl : cut a.castSucc≤x.val := by
      by_contra! H
      have be : good (j-1) := ⟨by omega, H⟩
      have := Nat.find_min' hgood be
      change j≤j-1 at this
      omega
    rw [←ha1] at hh
    let b : Fin (cut a.succ-cut a.castSucc) := ⟨x.val-cut a.castSucc,by omega⟩
    exact ⟨⟨a,b⟩,Fin.ext (by change cut a.castSucc+(x.val-cut a.castSucc)=x.val; omega)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun _ _ => rfl⟩

#print axioms cut_axis_equivalence
end VolumePaper.FixedEnd
