import VolumePaper.PairEndFixedGroupBox
import VolumePaper.PairEndFixedCoreWeights

namespace VolumePaper.PairEnd.FiveFixedCore
open Finset Matrix VolumePaper.Model
open scoped BigOperators
noncomputable section

def binSize : Fin 3→ℕ := ![1,1,0]

def spectralLabels : (Fin 3 ⊕ (Σ j,Fin (binSize j)))→Fin 5
  | .inl j => j.castLE (by decide)
  | .inr j => if j.1=0 then 3 else 4

theorem spectralLabels_bijective : Function.Bijective spectralLabels := by decide

def labels : (Fin 3 ⊕ (Σ j,Fin (binSize j)))≃Fin 5 :=
  Equiv.ofBijective spectralLabels spectralLabels_bijective

theorem fixed_five_core_lower (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) {A0 α b a B F L : ℝ}
    (A00 : 0≤A0) (A0v : A0≤v 2) (vα : v 2≤α)
    (b0 : 0<b) (b1 : b≤v 1) (a0 : 0<a) (a1 : a≤v 0)
    (αa : α≤a) (αb : α≤b)
    (B0 : 0≤B) (B1 : B≤v 3) (F0 : 0≤F) (F1 : F≤v 4)
    (V : Square 3) (Vorth : Orthogonal V)
    (det : ∀l : Fin 3,(V.submatrix l.succAbove Fin.castSucc).det≠0)
    (test : ∀l : Fin 3,
      let X := V.submatrix l.succAbove Fin.castSucc
      let w := fun i => V (l.succAbove i) (Fin.last 2)
      let t : Fin 3→ℝ := ![B,F,0]
      let Q := X⁻¹*(A0 • vecMulVec w w+diagonal (t ∘ l.succAbove))*X⁻¹ᵀ
      L≤1+fixedCoreMerit (diagonal ![a,b]) Q α) :
    min (b+F) L≤x v 2 := by
  let T : Fin 3→ℝ := ![B,F,0]
  have first (j : Fin 2) : labels (.inl j.castSucc)=j.castAdd 3 := by fin_cases j <;> rfl
  have head (i : Fin 2) : (![a,b] : Fin 2→ℝ) i≤v (i.castAdd 3) := by
    fin_cases i <;> first | exact a1 | exact b1
  have base (i : Fin 2) : b≤v (i.castAdd 3) := by
    fin_cases i <;> first | exact b1 | exact b1.trans (ord (by decide : (0:Fin 5)≤1))
  have cap (i : Fin 2) : α≤(![a,b] : Fin 2→ℝ) i := by
    fin_cases i <;> first | exact αa | exact αb
  have Tp i : 0≤T i := by fin_cases i <;> first | exact B0 | exact F0 | exact le_rfl
  have loads (i : Fin 3) : T i≤∑j : Fin (binSize i),v (labels (.inr ⟨i,j⟩)) := by
    fin_cases i
    · change B≤∑j : Fin 1,v (labels (.inr ⟨0,j⟩))
      rw [Fin.sum_univ_one]
      exact B1
    · change F≤∑j : Fin 1,v (labels (.inr ⟨1,j⟩))
      rw [Fin.sum_univ_one]
      exact F1
    · change 0≤∑j : Fin 0,v (labels (.inr ⟨2,j⟩))
      simp
  have tails : ∀ i,i∉matchedPositions (Fin.castAddEmb 3 : Fin 2↪Fin 5) → v i≤v 2 := by
    intro i skip
    apply ord
    fin_cases i <;> first | decide | exact (skip (by decide)).elim
  have mass' : (∑i : Fin 5,if i∈matchedPositions (Fin.castAddEmb 3 : Fin 2↪Fin 5)
      then 0 else v i)=1 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    change 0+(0+(v 2+(v 3+(v 4+0))))=1
    linarith only [mass]
  have h := fixed_group_box (m:=3) binSize labels first v vp ord (v 2) A0 α b rfl
    A00 A0v vα b0 ![a,b] (by intro i;fin_cases i <;> first | exact a0 | exact b0)
    head base cap T Tp loads tails mass' V Vorth det L test
  have active : (∑ i : Fin 3,if 2 ≤ i.val then v (i.natAdd 2) else 0)=v 4 := by
    rw [Fin.sum_univ_three]
    change 0+0+v 4=v 4
    ring
  rw [active] at h
  exact (min_le_min (add_le_add_right F1 b) le_rfl).trans h

#print axioms fixed_five_core_lower
end
end VolumePaper.PairEnd.FiveFixedCore
