import VolumePaper.FixedEndPairBalancedEnumerate
import VolumePaper.FixedEndPairLocalData

namespace VolumePaper.FixedEnd.PairLocal
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

def singletonCount (n : ℕ) : ℕ := n/3+(if n%3=1 then 1 else 0)
def doubleCount (n : ℕ) : ℕ := n/3+(if n%3=2 then 1 else 0)

theorem balanced_counts (n : ℕ) (hn : 3≤n) :
    0<singletonCount n ∧ 0<doubleCount n ∧ singletonCount n+2*doubleCount n=n ∧
      n≤3*singletonCount n+2 ∧ 3*singletonCount n≤n+2 ∧
      n≤3*doubleCount n+2 ∧ 3*doubleCount n≤n+2 := by
  have e : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases e with e|e|e <;> simp [singletonCount,doubleCount,e] <;> omega

/-- Exact physical layout with a repeated balanced occupancy, the two
largest ordered eigenvalues in the first two signal columns, the smallest
in the remaining signal column, and ordered original contrasts in bins. -/
def makeBalancedLayout {k : ℕ} (kp : 0<k) (w : Fin (k+2)→ℝ) (ord : Antitone w) :
    BalancedLayout w := by
  let n := k+2
  let p := singletonCount n
  let h := doubleCount n
  have ct := balanced_counts n (show 3≤n by dsimp [n]; omega)
  have pp := ct.1
  have hp := ct.2.1
  have mass := ct.2.2.1
  let d := threeSize (p-1) (h-1) (h-1)
  let P : ℝ := (p:ℝ)/(n:ℝ)
  let H : ℝ := (h:ℝ)/(n:ℝ)
  let f := decide (H≤P)
  have dc : (p-1)+(h-1)+(h-1)=k-1 := by dsimp [n] at mass; omega
  have rc : p+h+h=k+2 := by dsimp [n] at mass; omega
  let rowIso : (Σ g : Fin 3,Fin (d g+1)) ≃ (Σ g : Fin 3,Fin (threeSize p h h g)) :=
    Equiv.sigmaCongrRight (fun g => finCongr (by
      fin_cases g <;> norm_num [d,threeSize] <;> omega))
  let e := ((threeBlockEquiv (p-1) (h-1) (h-1)).trans (finCongr dc))
  let ax := (Equiv.sumCongr (Equiv.refl (Fin 3)) e).trans (localInverseAxes k kp f)
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  refine ⟨d,(rowIso.trans (threeBlockEquiv p h h)).trans (finCongr rc),ax,H,P,?_,?_,?_,?_⟩
  · change P+2*H=1
    dsimp [P,H]
    field_simp
    exact_mod_cast mass
  · intro g
    change ((d g+1:ℕ):ℝ)/(n:ℝ)=occupancy P H g
    have Psub : ((p-1:ℕ):ℝ)+1=(p:ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤p))
    have Hsub : ((h-1:ℕ):ℝ)+1=(h:ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤h))
    fin_cases g <;> norm_num [occupancy,d,threeSize,P,H,Psub,Hsub]
  · intro g i j le
    apply ord
    change (ax (.inr ⟨g,i⟩)).val≤(ax (.inr ⟨g,j⟩)).val
    change (localInverseAxes k kp f (.inr (e ⟨g,i⟩))).val≤
      (localInverseAxes k kp f (.inr (e ⟨g,j⟩))).val
    rw [local_inverse_axes_inr,local_inverse_axes_inr]
    change threeOffset (p-1) (h-1) g+i.val+2≤threeOffset (p-1) (h-1) g+j.val+2
    exact Nat.add_le_add_right (Nat.add_le_add_left le _) _
  · constructor
    · intro hh
      have ff : f=true := decide_eq_true hh
      apply ord
      change (localInverseAxes k kp f (.inl 1)).val≤(localInverseAxes k kp f (.inl 0)).val
      rw [local_inverse_axes_zero,local_inverse_axes_one,ff]
      decide
    · intro hh
      have ff : f=false := decide_eq_false (not_le.mpr hh)
      apply ord
      change (localInverseAxes k kp f (.inl 0)).val≤(localInverseAxes k kp f (.inl 1)).val
      rw [local_inverse_axes_zero,local_inverse_axes_one,ff]
      decide

theorem make_balanced_labels {k : ℕ} (kp : 0<k) (w : Fin (k+2)→ℝ) (ord : Antitone w) :
    let L := makeBalancedLayout kp w ord
    L.P=(singletonCount (k+2):ℝ)/((k+2:ℕ):ℝ) ∧
    L.h=(doubleCount (k+2):ℝ)/((k+2:ℕ):ℝ) ∧
    (L.u=w 0 ∧ L.v=w 1 ∨ L.u=w 1 ∧ L.v=w 0) ∧
    L.c=w (Fin.last (k+1)) ∧
    (∀g j,2≤(L.axes (.inr ⟨g,j⟩)).val ∧ (L.axes (.inr ⟨g,j⟩)).val<k+1) := by
  let L := makeBalancedLayout kp w ord
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · let e := decide ((doubleCount (k+2):ℝ)/((k+2:ℕ):ℝ)≤(singletonCount (k+2):ℝ)/((k+2:ℕ):ℝ))
    change w (localInverseAxes k kp e (.inl 0))=w 0 ∧
        w (localInverseAxes k kp e (.inl 1))=w 1 ∨
      w (localInverseAxes k kp e (.inl 0))=w 1 ∧
        w (localInverseAxes k kp e (.inl 1))=w 0
    cases e
    · left
      exact ⟨congrArg w (Fin.ext (local_inverse_axes_zero k kp false)),
        congrArg w (Fin.ext (local_inverse_axes_one k kp false))⟩
    · right
      exact ⟨congrArg w (Fin.ext (local_inverse_axes_zero k kp true)),
        congrArg w (Fin.ext (local_inverse_axes_one k kp true))⟩
  · apply congrArg w
    apply Fin.ext
    exact local_inverse_axes_two k kp _
  · intro g j
    let e := decide ((doubleCount (k+2):ℝ)/((k+2:ℕ):ℝ)≤(singletonCount (k+2):ℝ)/((k+2:ℕ):ℝ))
    have axis : ∃ i : Fin (k-1), (L.axes (.inr ⟨g,j⟩)).val=i.val+2 := by
      refine ⟨((threeBlockEquiv (singletonCount (k+2)-1) (doubleCount (k+2)-1) (doubleCount (k+2)-1)).trans
        (finCongr (by
          have h := balanced_counts (k+2) (by omega)
          obtain ⟨hp,hh,he,_⟩ := h
          omega))) ⟨g,j⟩, ?_⟩
      exact local_inverse_axes_inr k kp e _
    obtain ⟨i,eq⟩ := axis
    have lt := i.isLt
    rw [eq]
    omega

theorem make_balanced_reserve {k : ℕ} (kp : 1<k) (w : Fin (k+2)→ℝ) (ord : Antitone w)
    (wp : ∀ i,0<w i) (norm : ∑i,w i=1) :
    let L := makeBalancedLayout (show 0<k by omega) w ord
    0<L.t ∧ L.c/L.t≤1/((k:ℝ)-1) := by
  let L := makeBalancedLayout (show 0<k by omega) w ord
  have ⟨_,_,_,c,lab⟩ := make_balanced_labels (show 0<k by omega) w ord
  change L.c=w (Fin.last (k+1)) at c
  have lo (q : Σ g, Fin (L.d g)) : L.c≤w (L.axes (.inr q)) := by
    rw [c]
    exact ord (Nat.le_of_lt_succ (L.axes (.inr q)).isLt)
  have mass : (∑q : Σ g,Fin (L.d g),w (L.axes (.inr q)))=L.t := by
    rw [Fintype.sum_sigma]
    exact L.total_piles norm
  have count : Fintype.card (Σ g,Fin (L.d g))=k-1 := by
    have v := Fintype.card_congr L.axes
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at v
    omega
  have ca : ((k:ℝ)-1)*L.c≤L.t := by
    have h := sum_le_sum (s:=univ) (fun q _ => lo q)
    rwa [sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,mass] at h
  have pos : 0<L.c := wp _
  have den : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast kp)
  have tt : 0<L.t := (mul_pos den pos).trans_le ca
  exact ⟨tt,(div_le_div_iff₀ tt den).mpr (by simpa only [one_mul,mul_comm] using ca)⟩

#print axioms make_balanced_labels
#print axioms make_balanced_reserve
end
end VolumePaper.FixedEnd.PairLocal
