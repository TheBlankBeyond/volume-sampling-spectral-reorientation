import VolumePaper.FixedEndDirectNormalization

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

def massAfter {n : ℕ} (w : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ j∈univ.filter (fun j => r≤j.val),w j

theorem mass_after_initial {n r : ℕ} (hr : r≤n) (v : Fin n → ℝ) :
    massAfter v r=∑ j∈(matchedPositions (Fin.castLEEmb hr))ᶜ,v j := by
  have eq : univ.filter (fun j : Fin n => r≤j.val)=(matchedPositions (Fin.castLEEmb hr))ᶜ := by
    ext j; simp [mem_initial_heads,not_lt]
  rw [massAfter,eq]

theorem split_mass_after {n r b : ℕ} (v : Fin n→ℝ) (hrb : r≤b) (hbn : b≤n) :
    (∑ i : Fin (b-r),v ⟨r+i.val,by have := i.isLt; omega⟩)+massAfter v b=massAfter v r := by
  let R := univ.filter (fun j : Fin n => r≤j.val)
  let B := univ.filter (fun j : Fin n => b≤j.val)
  have sub : B⊆R := by intro j hj; simp only [B,R,mem_filter,mem_univ,true_and] at hj ⊢; omega
  have e : (∑ i : Fin (b-r),v ⟨r+i.val,by have := i.isLt; omega⟩)=∑ j∈R\B,v j := by
    apply sum_bij (fun (i : Fin (b-r)) _ => (⟨r+i.val,by have := i.isLt; omega⟩ : Fin n))
    · intro i _
      simp [R,B]; have := i.isLt; omega
    · intro i _ j _ eq
      have he := congrArg Fin.val eq
      apply Fin.ext
      change r+i.val=r+j.val at he; omega
    · intro j hj
      simp [R,B] at hj
      exact ⟨⟨j.val-r,by omega⟩,mem_univ _,Fin.ext (by dsimp; omega)⟩
    · intros; rfl
  rw [e]
  exact sum_sdiff sub

def bandRank (k M : ℕ) : ℕ → ℕ
  | 0 => k+1
  | j+1 => let r := bandRank k M j; r+1+k*((r+1).choose 2)*M^3

/-- A computable list of cut positions contains a band of mass at most
1/M. Every spectral weight beyond that band is bounded by its distance
from the first k, with the mass beyond k normalized to one. -/
theorem affordable_direct_band {k M : ℕ} (hk : 0<k) (hM : 0<M) :
    let R := bandRank k M (M+1)
    ∀ {n : ℕ},R≤n → ∀ (v : Fin n → ℝ), (∀ j,0≤v j) → Antitone v → massAfter v k=1 →
    ∃ r b : ℕ,k<r ∧ r<b ∧ b≤R ∧ k*((r+1).choose 2)*M^3≤b-k ∧
      massAfter v r-massAfter v b≤(M:ℝ)⁻¹ ∧ ∀ j : Fin n,b≤j.val → ((b-k:ℕ):ℝ)*v j≤1 := by
  let p := bandRank k M
  have step i : p i<p (i+1) := by change p i<p i+1+k*((p i+1).choose 2)*M^3; omega
  have inc : StrictMono p := strictMono_nat_of_lt_succ step
  have first i : k<p i := (show k<p 0 from Nat.lt_succ_self _).trans_le (inc.monotone (Nat.zero_le i))
  dsimp only
  intro n hn v hv sorted norm
  let mass (i : ℕ) := massAfter v (p i)
  have pos j : 0≤massAfter v j := sum_nonneg (fun i _ => hv i)
  have base : mass 0≤1 := by
    rw [←norm]
    exact sum_le_sum_of_subset_of_nonneg (by intro j hj; simp only [mem_filter,mem_univ,true_and] at hj ⊢
                                             exact (first 0).le.trans hj) (fun j _ _ => hv j)
  have small : ∃ i : Fin (M+1),mass i.val-mass (i.val+1)≤(M:ℝ)⁻¹ := by
    by_contra! high
    have decay : ∀ j, j≤M+1 → mass j≤mass 0-(j:ℝ)*(M:ℝ)⁻¹ := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj' : j<M+1 := by omega
        have h := high ⟨j,hj'⟩
        change (M:ℝ)⁻¹<mass j-mass (j+1) at h
        push_cast
        linarith [ih (by omega)]
    have bad := decay (M+1) le_rfl
    push_cast at bad
    have mp : 0<(M:ℝ) := by exact_mod_cast hM
    have eq : (M:ℝ)*(M:ℝ)⁻¹=1 := mul_inv_cancel₀ mp.ne'
    nlinarith only [bad,pos (p (M+1)),base,eq,inv_pos.mpr mp]
  obtain ⟨i,low⟩ := small
  let r := p i.val
  let b := p (i.val+1)
  have br : b≤p (M+1) := inc.monotone (by have := i.isLt; omega)
  have bn : b≤n := br.trans hn
  have room : k*((r+1).choose 2)*M^3≤b-k := by
    change k*((r+1).choose 2)*M^3≤r+1+k*((r+1).choose 2)*M^3-k
    have := first i.val; change k<r at this; omega
  refine ⟨r,b,first _,step _,br,room,low,?_⟩
  intro j hj
  have kr := (first i.val).le.trans (step i.val).le
  have split := split_mass_after v (r:=k) (b:=b) kr bn
  have floor : (∑ _i : Fin (b-k),v j)≤∑ i : Fin (b-k),v ⟨k+i.val,by have := i.isLt; omega⟩ := by
    apply sum_le_sum
    intro i _
    apply sorted
    change k+i.val≤j.val; have := i.isLt; omega
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at floor
  linarith only [floor,split,norm,pos b]

end
end VolumePaper.FixedEnd
