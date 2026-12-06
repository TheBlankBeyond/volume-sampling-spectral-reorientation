import VolumePaper.FixedEndInverseSpectralBlocks
import VolumePaper.FixedEndInverseReserve

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
noncomputable section

/-- The smallest far weights can fill the reserve without raising its
mean appreciably, regardless of how large the retained head atoms are. -/
theorem inverse_reserve_diagonal_cap {n r b c N A : ℕ}
    (rb : r≤b) (bc : b≤c) (cn : c≤n) (bn : b<n)
    (hn : N=r+(c-b)) (ha : A=(b-r)+(n-c)) (pos : 0<A)
    (v : Fin n→ℝ) (vp : ∀ i,0≤v i) (ord : Antitone v)
    (δ u : ℝ) (δp : 0<δ) (up : 0<u)
    (AR : u*(n:ℝ)≤A) (BR : (b:ℝ)≤δ/2*((n-b:ℕ):ℝ))
    (bd : massAfter v r-massAfter v b≤u*(δ/2)) (S : massAfter v b≤1) :
    ∃ e : Fin N ⊕ Fin A ≃ Fin n,
      (∀ i : Fin N, (e (.inl i)).val = (if i.val<r then i.val else b+(i.val-r))) ∧
      (n:ℝ)*((∑ j : Fin A,v (e (.inr j)))/(A:ℝ))≤massAfter v b+δ := by
  obtain ⟨e,hL,_,sum⟩ := inverse_spectral_blocks rb bc cn hn ha v
  refine ⟨e,hL,?_⟩
  rw [sum]
  have ap : 0<(A:ℝ) := by exact_mod_cast pos
  have nb : 0<((n-b:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt bn
  have sp : 0≤massAfter v b := sum_nonneg (fun i _ => vp i)
  have n0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have d : (n:ℝ)/((n-b:ℕ):ℝ)≤1+δ/2 := by
    apply (div_le_iff₀ nb).mpr
    have e : (n:ℝ)=(b:ℝ)+((n-b:ℕ):ℝ) := by
      rw [Nat.cast_sub bn.le]
      ring
    calc
      _ = _ := e
      _ ≤ _ := by nlinarith only [BR]
  have top : (n:ℝ)*(massAfter v r-massAfter v b)/(A:ℝ)≤δ/2 := by
    apply (div_le_iff₀ ap).mpr
    calc
      _ ≤ (n:ℝ)*(u*(δ/2)) := mul_le_mul_of_nonneg_left bd n0
      _ = (u*(n:ℝ))*(δ/2) := by ring
      _ ≤ _ := by
        rw [mul_comm (δ/2) (A:ℝ)]
        exact mul_le_mul_of_nonneg_right AR (by positivity)
  have fa : ((n-c:ℕ):ℝ)≤A := by
    exact_mod_cast (show n-c≤A by omega)
  have suffix : massAfter v c≤(A:ℝ)*massAfter v b/((n-b:ℕ):ℝ) := by
    apply (le_div_iff₀ nb).mpr
    calc
      _ = ((n-b:ℕ):ℝ)*massAfter v c := mul_comm _ _
      _ ≤ ((n-c:ℕ):ℝ)*massAfter v b := reserve_suffix_average bc cn v ord
      _ ≤ _ := mul_le_mul_of_nonneg_right fa sp
  have tail : (n:ℝ)*massAfter v c/(A:ℝ)≤massAfter v b+δ/2 := by
    calc
      _ ≤ (n:ℝ)*((A:ℝ)*massAfter v b/((n-b:ℕ):ℝ))/(A:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left suffix n0) ap.le
      _ = ((n:ℝ)/((n-b:ℕ):ℝ))*massAfter v b := by field_simp [ap.ne',nb.ne']
      _ ≤ (1+δ/2)*massAfter v b := mul_le_mul_of_nonneg_right d sp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left S (by positivity : 0≤δ/2)]
  calc
    _ = (n:ℝ)*(massAfter v r-massAfter v b)/(A:ℝ)+(n:ℝ)*massAfter v c/(A:ℝ) := by ring
    _ ≤ _ := by linarith only [top,tail]

#print axioms inverse_reserve_diagonal_cap
end
end VolumePaper.FixedEnd
