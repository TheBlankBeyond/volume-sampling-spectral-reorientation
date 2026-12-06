import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model
open scoped Topology BigOperators

theorem concentrated_low_profile {a b c L : ℝ} (hL : L≤2/3) (ha : a≤2/3)
    (hc : 0≤c) (hcb : c≤b) (hba : b≤a) (hm : a+b+c=1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,3<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (hal : ∀i : Fin 3,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (![a,b,c] i)))
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L)) :
    a=1/2 ∧ b=1/2 ∧ L=2/3 := by
  have h0 : Tendsto (fun j => w j 0) atTop (𝓝 a) := hal 0
  have h1 : Tendsto (fun j => w j 1) atTop (𝓝 b) := hal 1
  have nogap : ¬∃δ : ℝ,0<δ ∧ ∀ᶠ j in atTop,2/3+δ<rho (fun i => (w j i)⁻¹) (k j) := by
    rintro ⟨δ,hδ,H⟩
    have F := (tendsto_order.1 hρ).2 (2/3+δ) (by linarith only [hδ,hL])
    obtain ⟨j,hj,hj'⟩ := (H.and F).exists
    exact lt_asymm hj hj'
  by_cases hz : c=0
  · have eq : a=1/2 := by
      by_contra hn
      have hh : 1/2<a := lt_of_le_of_ne (by linarith only [hm,hz,hba]) (Ne.symm hn)
      have B : b=1-a := by linarith only [hm,hz]
      rw [B] at h1
      exact nogap (unequal_two_atom_gap hh ha k hk (fun j => by have := hd j; omega) w hw hs ord h0 h1)
    have eq' : b=1/2 := by linarith only [hm,hz,eq]
    rw [eq] at h0
    rw [eq'] at h1
    exact ⟨eq,eq',tendsto_nhds_unique hρ
      (inverse_equal_atoms_sufficient hk (fun j => by have := hd j; omega) w hw hs ord h0 h1)⟩
  have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
  exfalso
  apply nogap
  rcases hcb.eq_or_lt with he|he
  · subst c
    apply repeated_three_atom_gap (A:=b) (v:=a) hc' (hc'.trans_le hba) (by linarith only [ha,hm])
      (by linarith only [hm]) (Equiv.refl _) k hk hd w hw hs ord
    exact hal
  rcases hba.eq_or_lt with hh|hh
  · subst b
    apply repeated_three_atom_gap (A:=a) (v:=c) (hc'.trans he) hc' (by linarith only [hc',he])
      (by linarith only [hm]) Fin.revPerm k hk hd w hw hs ord
    intro i
    fin_cases i <;> first | exact hal 0 | exact hal 1 | exact hal 2
  exact distinct_three_atom_gap hc' he hh ha hm k hk hd w hw hs ord hal

end VolumePaper.PairEnd
