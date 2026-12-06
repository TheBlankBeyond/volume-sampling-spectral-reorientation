import VolumePaper.MultiEndDirectOrientation
import VolumePaper.MultiEndReserve

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

abbrev NoiseAxes (N : ℕ) (d : Fin N → ℕ) := Fin N ⊕ (Σ i,Fin (d i))
abbrev PileRows (N : ℕ) (d : Fin N → ℕ) := Σ i,Fin (d i+1)

def physicalLabels {n N p u : ℕ} (d : Fin N → ℕ)
    (f : NoiseAxes N d ⊕ (Fin p ⊕ Fin u) ≃ Fin n) :
    PileRows N d ⊕ (Fin p ⊕ Fin u) ≃ Fin n :=
  (Equiv.sumCongr (pileAxes d).symm (Equiv.refl _)).trans f

/-- Combine the active pile orientation and an independently chosen reserve
orientation into the full prescribed physical spectrum, with zero coupling
to every isolated axis. -/
theorem direct_orientation_layout {n N p u r : ℕ} (d : Fin N → ℕ)
    (f : NoiseAxes N d ⊕ (Fin p ⊕ Fin u) ≃ Fin n)
    (noise : ∀ i,Fin (d i) → ℝ) (hn : ∀ i j,0<noise i j)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (hV : Parseval V)
    (Q : Square p) (hQ : Orthogonal Q) :
    ∃ (O : Square n) (P : ∀ i,Square (d i+1)), Orthogonal O ∧
      let phys := physicalLabels d f
      (∀ i a j,O (phys (.inl ⟨i,a⟩)) (f (.inl (.inl (idx j))))=P i a 0*V i j) ∧
      (∀ y : Fin p ⊕ Fin u,∀ j : NoiseAxes N d,O (phys (.inr y)) (f (.inl j))=0) ∧
      (∀ i a j,O (phys (.inl ⟨i,a⟩)) (f (.inl (.inr ⟨i,j⟩)))=P i a j.succ) ∧
      (∀ i j,i≠j → ∀ a b,O (phys (.inl ⟨i,a⟩)) (f (.inl (.inr ⟨j,b⟩)))=0) ∧
      (∀ i a, P i a 0 ≠ 0 ∧ ∑ j,noise i j*(P i a j.succ)^2=(∑ j,noise i j)*(P i a 0)^2) ∧
      (∀ i j,O (phys (.inr (.inl i))) (f (.inr (.inl j)))=Q i j) ∧
      (∀ y : PileRows N d,∀ j,O (phys (.inl y)) (f (.inr (.inl j)))=0) ∧
      (∀ i : Fin u,∀ j,O (phys (.inr (.inr i))) (f (.inr (.inl j)))=0) := by
  classical
  let E := Fintype.equivFin (PileRows N d)
  let F := (pileAxes d).trans E
  let T := @finSumFinEquiv p u
  let G := (Equiv.sumCongr F.symm T.symm).trans f
  let phys := physicalLabels d f
  obtain ⟨A,W,P,hA,hW,hP,frame,signal,contrast,cross,variance⟩ :=
    orient_noise_piles d noise hn E F idx V hV
  let R := universal_block T Q
  have hR := universal_block_orthogonal T Q hQ
  let O := two_orient G A R
  have ortho := two_orient_orthogonal G A R hA hR
  have ga (x : PileRows N d) : phys (.inl x) = G (.inl (E x)) := by
    simp [phys,G,F,physicalLabels]
  have gb (x : Fin p ⊕ Fin u) : phys (.inr x) = G (.inr (T x)) := by
    simp [phys,G,physicalLabels]
  have sa (x : NoiseAxes N d) : f (.inl x)=G (.inl (F x)) := by simp [G]
  have sb (x : Fin p ⊕ Fin u) : f (.inr x)=G (.inr (T x)) := by simp [G]
  have aa (x : PileRows N d) (y : NoiseAxes N d) : O (phys (.inl x)) (f (.inl y))=A (E x) (F y) := by
    rw [ga,sa]
    simp [O,two_orient,Matrix.submatrix_apply]
  have ba (x : Fin p ⊕ Fin u) (y : NoiseAxes N d) : O (phys (.inr x)) (f (.inl y))=0 := by
    rw [gb,sa]
    simp [O,two_orient,Matrix.submatrix_apply]
  have ab (x : PileRows N d) (y : Fin p ⊕ Fin u) : O (phys (.inl x)) (f (.inr y))=0 := by
    rw [ga,sb]
    simp [O,two_orient,Matrix.submatrix_apply]
  have bb (x y : Fin p ⊕ Fin u) : O (phys (.inr x)) (f (.inr y)) =
      (fromBlocks Q 0 0 (1 : Square u)) x y := by
    rw [gb,sb]
    simp [O,R,two_orient,universal_block,Matrix.submatrix_apply]
  exact ⟨O,P,ortho,fun i a j => by rw [aa,signal,frame],
    ba,fun i a j => (aa _ _).trans (contrast i a j),
    fun i j ne a b => (aa _ _).trans (cross i j ne a b),variance,
    fun i j => bb _ _,fun x j => ab _ _,fun i j => bb _ _⟩

#print axioms direct_orientation_layout
end VolumePaper.MultiEnd
