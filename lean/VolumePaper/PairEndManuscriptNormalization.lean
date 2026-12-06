import VolumePaper.PairEndDirectRoundedBracket
import VolumePaper.FixedEndPairInverseFrameBridge

namespace VolumePaper.PairEnd
open Finset VolumePaper.FixedEnd.PairLocal
open scoped BigOperators

theorem rounded_tail_matches_ceiling (m : ℕ) (hm : 2≤m) :
    roundedTailCount m=1+3*⌈((m:ℝ)-1)/3⌉₊ := by
  let c := (m-1+2)/3
  have cp : 0<c := by dsimp [c];omega
  have r : m-1<3*c+1 := by dsimp [c];omega
  have l : 3*(c-1)<m-1 := by dsimp [c];omega
  have z : ⌈((m:ℝ)-1)/3⌉₊=c := by
    apply (Nat.ceil_eq_iff cp.ne').mpr
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
      have L : ((3*(c-1):ℕ):ℝ)<(m-1:ℕ) := by exact_mod_cast l
      push_cast [Nat.sub_le_iff_le_add,show 1≤m by omega,cp.le] at L
      linarith only [L]
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
      have R : ((m-1:ℕ):ℝ)≤(3*c:ℕ) := by exact_mod_cast (show m-1≤3*c by omega)
      push_cast [show 1≤m by omega] at R
      linarith only [R]
  rw [z]
  rfl

def manuscriptPairCounts (n : ℕ) : Fin 3→ℕ :=
  ![doubleCount n,doubleCount n,singletonCount n]

theorem balanced_pair_root_matches_manuscript (n : ℕ) (hn : 3≤n) :
    let N := manuscriptPairCounts n
    let p := fun i=>(N i:ℝ)/(n:ℝ)
    (∀i,0<N i) ∧ (∑i,N i)=n ∧ (∀i j,N i≤N j+1) ∧
    1<balancedFrameRoot n ∧ (∑i,p i/(balancedFrameRoot n-1+2*p i))=1 ∧
    (∀ b : ℝ,1<b → (∑i,p i/(b-1+2*p i))=1 → b=balancedFrameRoot n) := by
  intro N p
  obtain ⟨s,h,sum,sl,su,hl,hu⟩ := balanced_counts n hn
  have A (i : Fin 3) : 0<N i := by
    fin_cases i <;> first | exact h | exact s
  have B : (∑i,N i)=n := by
    rw [Fin.sum_univ_three]
    change doubleCount n+doubleCount n+singletonCount n=n
    omega
  have C (i j : Fin 3) : N i≤N j+1 := by
    have a : doubleCount n≤singletonCount n+1 := by omega
    have b : singletonCount n≤doubleCount n+1 := by omega
    fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact Nat.le_add_right _ _
  let x := (doubleCount n:ℝ)/(n:ℝ)
  let y := (singletonCount n:ℝ)/(n:ℝ)
  have xp : 0<x := div_pos (Nat.cast_pos.mpr h) (Nat.cast_pos.mpr (by omega))
  have yp : 0<y := div_pos (Nat.cast_pos.mpr s) (Nat.cast_pos.mpr (by omega))
  obtain ⟨lo,value⟩ := occupancy_spec xp yp
  let b := balancedFrameRoot n
  have bb : b=1+occupancyRoot x y := rfl
  have above : 1<b := by rw [bb]; linarith only [lo]
  have normalized : (∑i,p i/(b-1+2*p i))=1 := by
    rw [Fin.sum_univ_three]
    change x/(b-1+2*x)+x/(b-1+2*x)+y/(b-1+2*y)=1
    rw [bb,add_sub_cancel_left,←add_div]
    simpa only [two_mul] using value
  refine ⟨A,B,C,above,normalized,?_⟩
  intro t tp v
  have pd (i) : 0<p i := div_pos (Nat.cast_pos.mpr (A i)) (Nat.cast_pos.mpr (by omega))
  have dec (c d : ℝ) (cp : 1<c) (CD : c<d) :
      (∑i,p i/(d-1+2*p i))<∑i,p i/(c-1+2*p i) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    have low := pd i
    exact div_lt_div_of_pos_left low (by linarith only [cp,low]) (by linarith only [CD])
  rcases lt_trichotomy t b with e|e|e
  · have bad := dec t b tp e
    rw [normalized,v] at bad
    exact (lt_irrefl _ bad).elim
  · exact e
  · have bad := dec b t above e
    rw [v,normalized] at bad
    exact (lt_irrefl _ bad).elim

#print axioms rounded_tail_matches_ceiling
#print axioms balanced_pair_root_matches_manuscript
end VolumePaper.PairEnd
