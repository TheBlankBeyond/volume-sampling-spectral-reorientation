import VolumePaper.FixedEndPatternLimit
import VolumePaper.FixedEndProtectiveOrbit

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Count the groups visited by an actual k-coordinate selection as a
single repeated word, using all physical labels exactly once. -/
theorem selected_pile_word {n m k : ℕ} {d : Fin m → ℕ}
    (e : (Σ i, Fin (d i+1)) ≃ Fin n) (I : Finset (Fin n)) (hI : I.card=k) :
    ∃ f : Fin k → Fin m, ∀ j, wordCount f j=(pileSelected e I j).card := by
  let J := pileSelected e I
  let a : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simpa using hI)).symm
  let b : Fin k ≃ (Σ i, J i) := a.trans (selectedPileEquiv d e I).symm
  refine ⟨fun l => (b l).1,?_⟩
  intro j
  have eq := b.sum_comp (fun s => if s.1=j then 1 else 0 : (Σ i,J i) → ℕ)
  change (∑ l, if (b l).1=j then (1:ℕ) else 0)=∑ s : (Σ i, J i), if s.1=j then 1 else 0 at eq
  rw [sum_boole] at eq
  change (univ.filter (fun x => (b x).1=j)).card=(J j).card
  simp only [Nat.cast_id] at eq
  rw [eq,Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

/-- Convert an ordinary isotropic law into its prescribed Parseval row
frame by scaling each support vector by the square root of its mass. -/
theorem law_signal_parseval {m r : ℕ} (W : RMat m r) (p : Fin m → ℝ) (hp : Isotropic p W) :
    let V : RMat m r := fun j l => Real.sqrt (p j)*W j l
    Parseval V := by
  let V : RMat m r := fun j l => Real.sqrt (p j)*W j l
  have hm := (moment_gram p W).symm.trans hp.moment
  change Vᵀ*V=1
  rw [←hm]
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  simp only [V,transpose_apply,Matrix.mul_diagonal]
  nlinarith only [congrArg (fun y : ℝ => y*W j a*W j b) (Real.sq_sqrt (hp.positive j).le)]

/-- On a physical subset, the exact information matrix of the grouped
comparison equals the count- and pile-mass weighted design covariance. -/
theorem selected_pile_information {n m k r : ℕ} {d : Fin m → ℕ}
    (e : (Σ i, Fin (d i+1)) ≃ Fin n) (I : Finset (Fin n)) (f : Fin k → Fin m)
    (hcount : ∀ j, wordCount f j=(pileSelected e I j).card)
    (W : RMat m r) (p load : Fin m → ℝ) (hp : ∀ j, 0<p j) (b : ℝ)
    (hden : ∀ j, 0<load j-((wordCount f j:ℝ)-1)*b) :
    let V : RMat m r := fun j l => Real.sqrt (p j)*W j l
    let G := activePileRows e I V
    let L := diagonal (pileFloor e I load b)
    let g := fun j => p j*wordCount f j/(load j-((wordCount f j:ℝ)-1)*b)
    Gᵀ*L⁻¹*G=Wᵀ*diagonal g*W := by
  let J := pileSelected e I
  let ell := pileFloor e I load b
  let V : RMat m r := fun j l => Real.sqrt (p j)*W j l
  let G := activePileRows e I V
  let c := wordCount f
  let g := fun j => p j*c j/(load j-((c j:ℝ)-1)*b)
  have pos (j) : 0<ell j := by
    dsimp only [ell,pileFloor]
    rw [←hcount j]
    split_ifs with h
    · norm_num
    · exact div_pos (hden j) (by exact_mod_cast Nat.pos_of_ne_zero h)
  have inv : (diagonal ell)⁻¹=diagonal (fun j => (ell j)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,←diagonal_one]
    exact congrArg diagonal (funext (fun j => mul_inv_cancel₀ (pos j).ne'))
  change Gᵀ*(diagonal ell)⁻¹*G=Wᵀ*diagonal g*W
  rw [inv]
  ext a b'
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  simp only [Matrix.mul_diagonal,transpose_apply]
  by_cases h : (J j).Nonempty
  · have hp' : c j≠0 := (hcount j).trans_ne (card_ne_zero.mpr h)
    have he : ell j=(load j-((c j:ℝ)-1)*b)/c j := by simp [ell,pileFloor,←hcount j,c,hp']
    simp only [G,activePileRows,show (pileSelected e I j).Nonempty from h,if_true,V,he,g,inv_div]
    ring_nf
    rw [Real.sq_sqrt (hp j).le]
    ring
  · have hc : c j=0 := (hcount j).trans (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    simp [G,activePileRows,show ¬(pileSelected e I j).Nonempty from h,g,hc]

end
end VolumePaper.FixedEnd
