import VolumePaper.PairEndFiveSpectralTree

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model
open scoped BigOperators
noncomputable section

def slab (lo hi : ℤ) : Box :=
  ⟨⟨lo,hi⟩,⟨0,S⟩,⟨S/3,S⟩,⟨0,S⟩,⟨0,S⟩⟩

theorem normalized_fits_slab (v : Fin 5→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) {lo hi : ℤ} (fitsHead : holds ⟨lo,hi⟩ (v 1)) :
    fits (slab lo hi) v := by
  have s : 0<(S:ℝ) := by norm_num [S]
  have e : (S/3:ℤ)≤S := by decide
  have q : (S/3:ℤ)*3≤S := by decide
  have A : (1:ℝ)/3≤v 2 := by
    linarith only [ord (show (2:Fin 5)≤3 by decide),ord (show (2:Fin 5)≤4 by decide),mass]
  have h1 : v 1/v 0≤1 := (div_le_one (vp 0)).mpr (ord (by decide : (0:Fin 5)≤1))
  have h0 : 0≤v 1/v 0 := div_nonneg (vp _).le (vp _).le
  have pos01 (x : ℝ) (x0 : 0≤x) (x1 : x≤1) : holds ⟨0,S⟩ x := by
    refine ⟨by simpa using mul_nonneg s.le x0,?_⟩
    exact (mul_le_mul_of_nonneg_left x1 s.le).trans_eq (mul_one _)
  have A1 : v 2≤1 := by linarith only [mass,vp 3,vp 4]
  have J1 : v 3≤1 := by linarith only [mass,vp 2,vp 4]
  have F1 : v 4≤1 := by linarith only [mass,vp 2,vp 3]
  refine ⟨fitsHead,pos01 _ h0 h1,⟨?_,(pos01 _ (vp 2).le A1).2⟩,pos01 _ (vp 3).le J1,
    pos01 _ (vp 4).le F1⟩
  have p : ((S/3:ℤ):ℝ)*3≤(S:ℝ) := by exact_mod_cast q
  change ((S/3:ℤ):ℝ)≤(S:ℝ)*v 2
  nlinarith only [p,mul_le_mul_of_nonneg_left A s.le]

def adjacentSlabs : ℤ→List ℤ→List (ℤ×ℤ)
  | _,[] => []
  | lo,hi::rest => (lo,hi)::adjacentSlabs hi rest

def lastCut : ℤ → List ℤ → ℤ
  | lo, [] => lo
  | _, hi::rest => lastCut hi rest

theorem cover_adjacent_slabs (lo : ℤ) (cuts : List ℤ) (b : ℝ)
    (lb : (lo:ℝ)≤b) (ub : b≤(lastCut lo cuts:ℝ)) (hne : cuts≠[]) :
    ∃ z∈adjacentSlabs lo cuts,(z.1:ℝ)≤b ∧ b≤(z.2:ℝ) := by
  induction cuts generalizing lo with
  | nil => contradiction
  | cons hi rest ih =>
    by_cases h : b≤(hi:ℝ)
    · exact ⟨(lo,hi),by simp [adjacentSlabs],lb,h⟩
    · cases rest with
      | nil => exact (h ub).elim
      | cons x xs =>
        obtain ⟨z,hz,l,u⟩ := ih hi (le_of_lt (lt_of_not_ge h)) ub (by simp)
        exact ⟨z,List.mem_cons_of_mem _ hz,l,u⟩

theorem forest_sound {mark : Type} (dec : Box→Bool→mark→Bool)
    (lo : ℤ) (cuts : List ℤ) (hne : cuts≠[])
    (decks : ℕ→List (Fin 5→ℤ)) (coeff : ℚ) (c0 : 0≤coeff)
    (goal : ℝ) (strict : goal<(coeff:ℝ))
    (sound : ∀ B third m v,dec B third m=true → (∀i,0<v i) → Antitone v →
      v 2+v 3+v 4=1 → fits B v → goal<rho v 2)
    (cert : ∀ z∈adjacentSlabs lo cuts, ∃ T : Tree mark,
      check dec decks coeff (slab z.1 z.2) T=true)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (lb : (lo:ℝ)≤(S:ℝ)*v 1) (ub : (S:ℝ)*v 1≤(lastCut lo cuts:ℝ)) :
    goal<rho v 2 := by
  obtain ⟨z,hz,l,u⟩ := cover_adjacent_slabs lo cuts _ lb ub hne
  obtain ⟨T,ht⟩ := cert z hz
  exact tree_sound dec decks coeff c0 goal strict sound T v vp ord mass _
    (normalized_fits_slab v vp ord mass ⟨l,u⟩) ht

#print axioms forest_sound

end
end VolumePaper.PairEnd.FiveSpectral
