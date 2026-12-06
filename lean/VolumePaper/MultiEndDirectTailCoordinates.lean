import VolumePaper.MultiEndDirectFlattenedDeal
import VolumePaper.MultiEndDirectTailAverages
import VolumePaper.MultiEndTailSplit

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Head and bridge channels occupy subtype zero; other subtype channels
index the contrast batches. -/
def directCoreSplit (N d : ℕ) : (Fin N⊕(Fin d×Fin N))≃(Fin (d+1)×Fin N) where
  toFun | .inl i=>(0,i) | .inr (j,i)=>(j.succ,i)
  invFun := fun ⟨j,i⟩=>Fin.cases (.inl i) (fun t=>.inr (t,i)) j
  left_inv := by rintro (i|⟨j,i⟩) <;> simp
  right_inv := by rintro ⟨j,i⟩; refine Fin.cases ?_ (fun t=>?_) j <;> simp

noncomputable def directTailCoordinates {m N d b y : ℕ} (size : b+(N*d+y)=m) :
    (Fin b⊕(Fin (N*d)⊕Fin y))≃Fin m :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr size)

theorem direct_tail_coordinates {m N d b y : ℕ} (size : b+(N*d+y)=m) (mp : 0<m)
    (w : Fin m→ℝ) (wp : ∀j,0<w j) (ord : Antitone w) {c : ℝ} (cap : ∀i,w i≤c) :
    let t := directTailCoordinates size
    let B (i : Fin b) := w (t (.inl i))
    let C (i : Fin (N*d)) := w (t (.inr (.inl i)))
    let D (i : Fin y) := w (t (.inr (.inr i)))
    let A := extendedTail w (b+N*d)
    Antitone C ∧ Antitone D ∧ 0≤A ∧ A≤c ∧ (∀i,D i≤A) ∧
      (∑i,B i)+(∑i,C i)+(∑i,D i)=∑i,w i ∧ (b:ℝ)/m*(∑i,w i)≤∑i,B i ∧
      (∑i,D i)≤(y:ℝ)*c := by
  let t := directTailCoordinates size
  let B (i : Fin b) := w (t (.inl i))
  let C (i : Fin (N*d)) := w (t (.inr (.inl i)))
  let D (i : Fin y) := w (t (.inr (.inr i)))
  let A := extendedTail w (b+N*d)
  have bval (i : Fin b) : (t (.inl i)).val=i.val := rfl
  have cval (i : Fin (N*d)) : (t (.inr (.inl i))).val=b+i.val := rfl
  have dval (i : Fin y) : (t (.inr (.inr i))).val=b+(N*d+i.val) := rfl
  have sortedC : Antitone C := fun i j le=>ord (by
    change (t (.inr (.inl i))).val≤(t (.inr (.inl j))).val; rw [cval,cval]; omega)
  have sortedD : Antitone D := fun i j le=>ord (by
    change (t (.inr (.inr i))).val≤(t (.inr (.inr j))).val; rw [dval,dval]; omega)
  have apos : 0≤A := by dsimp [A,extendedTail]; split <;> first | exact (wp _).le | exact le_rfl
  have cp : 0<c := (wp ⟨0,mp⟩).trans_le (cap _)
  have ac : A≤c := by dsimp [A,extendedTail]; split <;> first | exact cap _ | exact cp.le
  have largest (i : Fin y) : D i≤A := by
    have hh : b+N*d<m := by have := i.isLt; omega
    change w (t (.inr (.inr i)))≤extendedTail w (b+N*d)
    rw [extendedTail,dif_pos hh]
    apply ord; change b+N*d≤(t (.inr (.inr i))).val; rw [dval]; omega
  have sum := Equiv.sum_comp t w
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,←add_assoc] at sum
  have sw := sum_le_sum (s:=univ) (fun (i : Fin y) _=>cap (t (.inr (.inr i))))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sw
  refine ⟨sortedC,sortedD,apos,ac,largest,sum,?_,sw⟩
  subst m
  have h := sorted_tail_prefix_average (p:=b) (q:=N*d+y) mp w ord
  simpa only [Nat.cast_add] using h

#print axioms direct_tail_coordinates
end VolumePaper.MultiEnd
