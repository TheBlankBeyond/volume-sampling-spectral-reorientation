import VolumePaper.PairEndOccupancy
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

/-- Load in the ith group when the tail is flat on p+1 positions,
one common position followed by p positions put into cyclic bins. -/
def flatCyclicLoad (p : ℕ) (i : Fin 3) : ℝ :=
  (((range p).filter (fun j => j%3=i.val)).card+1 : ℕ)/(p+1 : ℝ)

theorem cyclic_count_eq (p : ℕ) (i : Fin 3) :
    ((range p).filter fun j => j%3=i.val).card=(p+2-i.val)/3 := by
  induction p with
  | zero =>
    have h := i.isLt
    simp only [range_zero,filter_empty,card_empty,zero_add]
    omega
  | succ p ih =>
    rw [range_add_one,filter_insert]
    have po : p∉(range p).filter (fun j => j%3=i.val) := by simp
    by_cases e : p%3=i.val
    · rw [if_pos e,card_insert_of_notMem po,ih]
      have lo := i.isLt
      omega
    · rw [if_neg e,ih]
      have lo := i.isLt
      omega

theorem flat_cyclic_load_pos (p : ℕ) (i : Fin 3) : 0<flatCyclicLoad p i := by
  unfold flatCyclicLoad
  positivity

private theorem sum_three (f : Fin 3 → ℝ) : ∑ i,f i = f 0+f 1+f 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp
  ring

theorem flat_cyclic_occupancy_root (p : ℕ) :
    0<normalizedPrefix p ∧
      ∑ i : Fin 3,flatCyclicLoad p i/(normalizedPrefix p+2*flatCyclicLoad p i)=1 := by
  let q : ℝ := (p/3:ℕ)+1
  let d : ℝ := p+1
  have qp : 0<q := by dsimp [q]; positivity
  have dp : 0<d := by dsimp [d]; positivity
  have root (r l : ℝ) : 0<l → 0<r →
      (l/d)/(r/d+2*(l/d))=l/(r+2*l) := by
    intro lp rp
    rw [show r/d+2*(l/d)=(r+2*l)/d by ring,
      div_div_div_cancel_right₀ dp.ne']
  have loads (i : Fin 3) : flatCyclicLoad p i=(((p+2-i.val)/3 : ℕ)+1)/d := by
    rw [flatCyclicLoad,cyclic_count_eq]
    push_cast
    rfl
  rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h
  · have he (i : Fin 3) : (p+2-i.val)/3=p/3 := by have z := i.isLt; omega
    have eq : (3:ℝ)*q-2=d := by
      have eqn : 3*(p/3)=p := by omega
      dsimp [q,d]
      have ec : (3:ℝ)*(p/3:ℕ)=p := by exact_mod_cast eqn
      linarith only [ec]
    have H : normalizedPrefix p=q/d := by simp [normalizedPrefix,h,q,eq]
    rw [H]
    refine ⟨div_pos qp dp,?_⟩
    simp only [loads,he]
    change (∑ i : Fin 3,(q/d)/(q/d+2*(q/d)))=1
    rw [root _ _ qp qp]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [qp.ne']
    ring
  · have eq : (3:ℝ)*q-1=d := by
      have eqn : 3*(p/3)+1=p := by omega
      dsimp [q,d]
      have ec : (3:ℝ)*(p/3:ℕ)+1=p := by exact_mod_cast eqn
      linarith only [ec]
    have he₀ : (p+2-(0:Fin 3).val)/3=p/3+1 := by omega
    have he₁ : (p+2-(1:Fin 3).val)/3=p/3 := by omega
    have he₂ : (p+2-(2:Fin 3).val)/3=p/3 := by omega
    let z := occupancyRoot q (q+1)
    obtain ⟨zp,rr⟩ := occupancy_spec qp (show 0<q+1 by positivity)
    have H : normalizedPrefix p=z/d := by simp [normalizedPrefix,h,q,z,eq]
    rw [H]
    refine ⟨div_pos zp dp,?_⟩
    rw [sum_three]
    simp only [loads,he₀,he₁,he₂]
    push_cast
    change ((q+1)/d)/(z/d+2*((q+1)/d))+(q/d)/(z/d+2*(q/d))+
      (q/d)/(z/d+2*(q/d))=1
    rw [root _ _ (by positivity) zp,root _ _ qp zp]
    convert rr using 1 <;> ring
  · have eq : (3:ℝ)*q=d := by
      have eqn : 3*(p/3)+2=p := by omega
      dsimp [q,d]
      have ec : (3:ℝ)*(p/3:ℕ)+2=p := by exact_mod_cast eqn
      linarith only [ec]
    have he₀ : (p+2-(0:Fin 3).val)/3=p/3+1 := by omega
    have he₁ : (p+2-(1:Fin 3).val)/3=p/3+1 := by omega
    have he₂ : (p+2-(2:Fin 3).val)/3=p/3 := by omega
    let z := occupancyRoot (q+1) q
    obtain ⟨zp,rr⟩ := occupancy_spec (show 0<q+1 by positivity) qp
    have H : normalizedPrefix p=z/d := by
      simp [normalizedPrefix,h,q,z,eq,show (2:ℕ)≠1 by decide]
    rw [H]
    refine ⟨div_pos zp dp,?_⟩
    rw [sum_three]
    simp only [loads,he₀,he₁,he₂]
    push_cast
    change ((q+1)/d)/(z/d+2*((q+1)/d))+((q+1)/d)/(z/d+2*((q+1)/d))+
      (q/d)/(z/d+2*(q/d))=1
    rw [root _ _ (by positivity) zp,root _ _ qp zp]
    convert rr using 1 <;> ring

#print axioms flat_cyclic_occupancy_root
end
end VolumePaper.PairEnd
