import VolumePaper.PairEndBadLimit
import VolumePaper.PairEndWorst
import VolumePaper.PairEndBlockMerit

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model Hartley
open scoped BigOperators Topology

abbrev Region := Option (Fin 3)

def regionDiag (C : Square 3) (m : Fin 3 → ℝ) (V : ℝ) : Region → ℝ
  | none => V
  | some g => C g g+m g

def regionOff (C : Square 3) (m : Fin 3 → ℝ) : Region → Region → ℝ
  | some g,some k => if g=k then max 0 (C g g-m g) else C g k
  | _,_ => 0

def diffuseCap (h : ℕ) (u : ℕ → ℝ) : ℝ :=
  (∑j : Fin (2*h+1),bulkWeight u j)+(u 0-u (2*h))

/-- A single true physical worst pair forces one of just sixteen closed
inequalities, independent of the number of labels in the two blocks. -/
theorem finite_block_obstruction {h S k : ℕ} (hS : 0<S) (E : (Cell (2*h) ⊕ Fin S)≃Fin (k+2))
    (w : Fin (k+2) → ℝ) (hw : ∀i,0<w i) (a : Fin 3 → ℝ) (u : Fin 3 → ℕ → ℝ)
    (hu : ∀g,Antitone (u g)) (hn : ∀g t,0≤u g t)
    (hs : ∀x,w (E (.inl x))=cellWeights a (fun g j => u g j) x) (Q : Square 3) (hQ : Orthogonal Q) :
    let B : ℝ := (2*h+1:ℕ)
    let T := x (fun i => (w i)⁻¹) k/B
    let C := orientation a Q
    let m (g) := diffuseCap h (u g)
    let V := B*((∑i : Fin S,w (E (.inr i)))/(S:ℝ))
    ∃ l z : Region,BadPair T (regionDiag C m V l) (regionDiag C m V z) (regionOff C m l z) := by
  dsimp only
  let B : ℝ := (2*h+1:ℕ)
  have hB : 0<B := by dsimp [B]; positivity
  let C := orientation a Q
  let m (g) := diffuseCap h (u g)
  let V := B*((∑i : Fin S,w (E (.inr i)))/(S:ℝ))
  obtain ⟨O,hO,hL,hR,_,_⟩ := physical_inverse_blocks hS E w a _ hs Q hQ
  obtain ⟨i,j,_,worst⟩ := physical_worst_pair w hw O hO
  obtain ⟨hp,h₁,h₂,hcmp⟩ := worst B hB
  let D := B • orientation w O
  have H : BadPair (x (fun i => (w i)⁻¹) k/B) (D i i) (D j j) (D i j) := ⟨hp.le,h₁,h₂,hcmp⟩
  let tag : (Cell (2*h) ⊕ Fin S) → Region := Sum.elim (fun x => some x.2) (fun _ => none)
  have diag (t : Cell (2*h) ⊕ Fin S) : D (E t) (E t)≤regionDiag C m V (tag t) := by
    cases t with
    | inr q => exact le_of_eq (congrArg (B * ·) (hR q))
    | inl q =>
      rcases q with ⟨z,g⟩
      change B*orientation w O _ _≤C g g+m g
      rw [hL]
      have H' := (abs_le.mp (primary_diagonal_control h Q a u hu z g)).2
      dsimp only [C,m,diffuseCap,B]
      linarith only [H']
  have off (s t : Cell (2*h) ⊕ Fin S) : |regionOff C m (tag s) (tag t)|≤|D (E s) (E t)| := by
    rcases s with ⟨z,g⟩|v <;> rcases t with ⟨z',g'⟩|v'
    · change |if g=g' then max 0 (C g g-m g) else C g g'|≤|B*orientation w O _ _|
      rw [hL]
      by_cases eq : g=g'
      · subst g'
        rw [if_pos rfl,abs_of_nonneg (le_max_left ..)]
        apply max_le (abs_nonneg _)
        have hh := (abs_le.mp (primary_off_diagonal_control h Q a u hn hu z z' g)).1
        apply le_trans _ (le_abs_self _)
        dsimp only [C,m,diffuseCap,B]
        linarith only [hh]
      · rw [if_neg eq,primary_cross_scaled h Q a _ z z' g g' eq]
    all_goals exact (abs_zero.le.trans (abs_nonneg _))
  obtain ⟨l,rfl⟩ := E.surjective i
  obtain ⟨z,rfl⟩ := E.surjective j
  exact ⟨tag l,tag z,H.relax (diag l) (diag z) (off l z)⟩

end VolumePaper.PairEnd
