import VolumePaper.PairEndFourResidualHeights
import VolumePaper.PairEndTwoMomentMixture

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset
noncomputable section

def vertexMoment (H R : ℤ) (i : Fin 5) : ℤ := (i.val:ℤ)*H-R

def vertexValid (H R : ℤ) (i j : Fin 5) : Prop :=
  (vertexMoment H R i<0 ∧ 0<vertexMoment H R j) ∨ (i=j ∧ vertexMoment H R i=0)

instance (H R : ℤ) (i j : Fin 5) : Decidable (vertexValid H R i j) := by unfold vertexValid;infer_instance

def vertexExtra (H R : ℤ) (i j : Fin 5) (k : Fin 3) : ℤ :=
  if i=j then H*prefixCount i k else
    (vertexMoment H R j*prefixCount i k-vertexMoment H R i*prefixCount j k)/((j.val:ℤ)-(i.val:ℤ))

private theorem floor_le_ratio (a b : ℤ) (bp : 0<b) : ((a/b:ℤ):ℝ)≤(a:ℝ)/(b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast bp : (0:ℝ)<b)).mpr
  exact_mod_cast Int.ediv_mul_le a bp.ne'

theorem capped_vertex_mixture (H R : ℤ) (p : Fin 5→ℝ) (hp : 0<H)
    (nonneg : ∀i,0≤p i) (total : ∑i,p i=1) (balance : (∑i,p i*((i.val:ℝ)*H-R))=0) :
    ∃ w : Fin 5×Fin 5→ℝ,(∀ij,0≤w ij) ∧ (∑ij,w ij)=1 ∧
      (∀i j,0<w (i,j) → vertexValid H R i j) ∧
      ∀k : Fin 3,(∑ij,w ij*(vertexExtra H R ij.1 ij.2 k:ℝ))≤∑i,p i*((H:ℝ)*(prefixCount i k:ℝ)) := by
  let d (i : Fin 5) : ℝ := vertexMoment H R i
  have bal : ∑i,p i*d i=0 := by simpa only [d,vertexMoment,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using balance
  obtain ⟨w,wp,wt,marks,weighted⟩ := two_moment_decomposition p d nonneg total bal
  refine ⟨w,wp,wt,?_,?_⟩
  · intro i j h
    rcases marks i j h with ⟨hi,hj⟩|⟨rfl,hz⟩
    · apply Or.inl
      change (vertexMoment H R i:ℝ)<0 at hi
      change 0<(vertexMoment H R j:ℝ) at hj
      exact ⟨by exact_mod_cast hi,by exact_mod_cast hj⟩
    · apply Or.inr
      change (vertexMoment H R i:ℝ)=0 at hz
      exact ⟨rfl,by exact_mod_cast hz⟩
  · intro k
    apply weighted (fun i=>(H:ℝ)*(prefixCount i k:ℝ)) (fun i j=>(vertexExtra H R i j k:ℝ))
    · intro i j hi hj
      have e (s : Fin 5) : d s=(s.val:ℝ)*H-R := by simp [d,vertexMoment]
      have hr : (0:ℝ)<H := by exact_mod_cast hp
      have order : i.val<j.val := by
        have lt := hi.trans hj
        rw [e i,e j] at lt
        have prim : (i.val:ℝ)*H<(j.val:ℝ)*H := by linarith only [lt]
        have lr := (mul_lt_mul_iff_of_pos_right hr).mp prim
        exact_mod_cast lr
      have neq : i≠j := fun h=>Nat.ne_of_lt order (congrArg Fin.val h)
      have denom : 0<(j.val:ℤ)-(i.val:ℤ) := sub_pos.mpr (by exact_mod_cast order)
      rw [vertexExtra,if_neg neq]
      apply (floor_le_ratio _ _ denom).trans
      apply le_of_eq
      have dden : d j-d i=((j.val:ℝ)-(i.val:ℝ))*H := by rw [e i,e j];ring
      rw [dden]
      push_cast
      change (d j*(prefixCount i k:ℝ)-d i*(prefixCount j k:ℝ))/((j.val:ℝ)-i.val)=_
      field_simp <;> ring
    · intro i _
      simp [vertexExtra]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
