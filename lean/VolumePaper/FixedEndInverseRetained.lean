import VolumePaper.FixedEndBandSplit
import VolumePaper.FixedEndInverseDustRatio
import VolumePaper.FixedEndBands

namespace VolumePaper.FixedEnd
open Finset VolumeGeneral VolumePaper.Model
noncomputable section

private theorem ofFn_comp_cast {p n : ℕ} {α : Type*} (h : p=n) (f : Fin p→α) :
    List.ofFn (f ∘ finCongr h.symm)=List.ofFn f := by
  subst n
  rfl

/-- A nonnegative antitone list loses the most mass when one deletes
its leading entries. The competing set can have fewer than k labels. -/
theorem retained_sorted_tail_floor {n k : ℕ} (kn : k<n) (v : Fin n→ℝ)
    (vp : ∀ i,0≤v i) (ord : Antitone v)
    (I : Finset (Fin n)) (hI : I.card≤k) :
    massAfter v k≤∑ j∈Iᶜ,v j := by
  let H := matchedPositions (Fin.castLEEmb kn.le)
  let pivot : Fin n := ⟨k,kn⟩
  rw [mass_after_initial kn.le v]
  change (∑ j∈Hᶜ,v j)≤_
  have hcard : H.card=k := by simp [H,matchedPositions]
  have card : (I\H).card≤(H\I).card := by
    have a := card_sdiff_add_card_inter I H
    have b := card_sdiff_add_card_inter H I
    rw [inter_comm] at b
    omega
  have cast : ((I\H).card:ℝ)≤(H\I).card := by exact_mod_cast card
  have left : (∑ j∈I\H,v j)≤(I\H).card*v pivot := by
    have h := sum_le_sum (s:=I\H) (fun j hj => ord (show pivot≤j from Nat.le_of_not_gt
      (fun lt => (mem_sdiff.mp hj).2 ((mem_initial_heads _ j).mpr lt))))
    simpa using h
  have right : (H\I).card*v pivot≤∑ j∈H\I,v j := by
    have h := sum_le_sum (s:=H\I) (fun j hj => ord (show j≤pivot from
      ((mem_initial_heads _ j).mp (mem_sdiff.mp hj).1).le))
    simpa using h
  have mid := mul_le_mul_of_nonneg_right cast (vp pivot)
  have cut (A B : Finset (Fin n)) :
      (∑ j∈A\B,v j)+(∑ j∈A∩B,v j)=∑ j∈A,v j := by
    have hz : A\(A∩B)=A\B := by ext; simp
    simpa only [hz] using sum_sdiff (f:=v) (inter_subset_left (s₂:=B) (s₁:=A))
  have hi := cut I H
  have hh := cut H I
  rw [inter_comm] at hh
  linarith only [left,right,mid,hi,hh,sum_add_sum_compl I v,sum_add_sum_compl H v]

theorem prefix_then_far_list {n r b : ℕ} (rb : r≤b) (bn : b≤n)
    (v : Fin n→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v) :
    ∃ P : (Fin (r+(n-b)) ⊕ Fin (b-r))≃Fin n,
      let a (j : Fin r) := v ⟨j.val,by have := j.isLt; omega⟩
      let w (j : Fin (n-b)) := v ⟨b+j.val,by have := j.isLt; omega⟩
      let u (j : Fin (b-r)) := v (P (.inr j))
      (fun j => v (P (.inl j)))=(Fin.addCases a w : Fin (r+(n-b))→ℝ) ∧
      Antitone (Fin.addCases a w : Fin (r+(n-b))→ℝ) ∧
      (∑ j,w j)=massAfter v b ∧
      (∑ j,u j)=massAfter v r-massAfter v b ∧
      ∀ j : ℕ,esp (List.ofFn u++(List.ofFn a++List.ofFn w)) (j:ℤ)=elementary v j := by
  obtain ⟨P,t,te,tm,head,far,band⟩ := physical_band_split rb bn v ord
  refine ⟨P,?_⟩
  dsimp only
  let a (j : Fin r) := v ⟨j.val,by have := j.isLt; omega⟩
  let w (j : Fin (n-b)) := v ⟨b+j.val,by have := j.isLt; omega⟩
  let u (j : Fin (b-r)) := v (P (.inr j))
  change (fun j => v (P (.inl j)))=(Fin.addCases a w : Fin (r+(n-b))→ℝ) ∧
      Antitone (Fin.addCases a w : Fin (r+(n-b))→ℝ) ∧
      (∑ j,w j)=massAfter v b ∧ (∑ j,u j)=massAfter v r-massAfter v b ∧ _
  have ts : t=(Fin.addCases a w : Fin (r+(n-b))→ℝ) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.addCases_left]; exact head j
    · intro j; rw [Fin.addCases_right]; exact far j
  refine ⟨te.symm.trans ts,ts ▸ tm,?_,?_,?_⟩
  · apply sum_bij (fun j _ => (⟨b+j.val,by have := j.isLt; omega⟩ : Fin n))
    · intro j _; simp
    · intro i _ j _ h
      have z := congrArg Fin.val h
      change b+i.val=b+j.val at z
      exact Fin.ext (by omega)
    · intro j hj
      simp only [mem_filter,mem_univ,true_and] at hj
      have p := j.isLt
      exact ⟨⟨j.val-b,by omega⟩,mem_univ _,Fin.ext (by dsimp; omega)⟩
    · intros; rfl
  · have eq : (∑ j,u j)=∑ j : Fin (b-r),v ⟨r+j.val,by have := j.isLt; omega⟩ :=
      sum_congr rfl (fun i _ => band i)
    linarith only [eq,split_mass_after v rb bn]
  · intro j
    let E : Fin ((b-r)+(r+(n-b))) ≃ Fin n :=
      finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans P)
    have ap : List.ofFn a++List.ofFn w=List.ofFn t := by
      rw [ts,List.ofFn_add]
      congr 1
      · apply congrArg List.ofFn
        funext i
        change a i=Fin.addCases a w (i.castAdd (n-b))
        rw [Fin.addCases_left]
      · apply congrArg List.ofFn
        funext i
        rw [Fin.addCases_right]
    have eq : (b-r)+(r+(n-b))=n := by omega
    let σ : Equiv.Perm (Fin n) := (finCongr eq.symm).trans E
    have LP : List.ofFn u++List.ofFn t=List.ofFn (v ∘ σ) := by
      rw [show v ∘ σ=(v ∘ E) ∘ finCongr eq.symm from rfl,ofFn_comp_cast eq (v ∘ E)]
      conv_rhs => rw [List.ofFn_add]
      congr 1
      · apply congrArg List.ofFn
        funext i
        change v (P (.inr i))=v (E (i.castAdd (r+(n-b))))
        simp [E]
      · apply congrArg List.ofFn
        funext i
        rw [te]
        change v (P (.inl i))=v (E (i.natAdd (b-r)))
        simp [E]
    rw [ap,LP,universal_esp_ofFn,universal_elementary_permute]

theorem retained_mass_after_strip {n m r b : ℕ} (mr : m≤r) (rb : r≤b) (bn : b≤n)
    (v : Fin n→ℝ)
    (a : Fin r→ℝ) (ha : ∀ i,a i=v ⟨i.val,by have := i.isLt; omega⟩)
    (w : Fin (n-b)→ℝ) (hw : (∑ j,w j)=massAfter v b) :
    massAfter (Fin.addCases a w : Fin (r+(n-b))→ℝ) m =
      massAfter v m-(massAfter v r-massAfter v b) := by
  let t : Fin (r+(n-b))→ℝ := Fin.addCases a w
  have e (i : Fin (r-m)) :
      t ⟨m+i.val,by have := i.isLt; omega⟩=
        v ⟨m+i.val,by have := i.isLt; omega⟩ := by
    let j : Fin r := ⟨m+i.val,by have := i.isLt; omega⟩
    change (Fin.addCases a w : Fin (r+(n-b))→ℝ) (j.castAdd (n-b))=_
    simp only [Fin.addCases_left,ha,j]
  have far : massAfter t r=∑ j,w j := by
    symm
    apply sum_bij (fun j _ => j.natAdd r)
    · intro j _
      simp
    · intro i _ j _ h
      exact Fin.natAdd_injective (n-b) r h
    · intro j hj
      simp only [mem_filter,mem_univ,true_and] at hj
      have jl := j.isLt
      exact ⟨⟨j.val-r,by omega⟩,mem_univ _,Fin.ext (by simp; omega)⟩
    · intro j _
      change w j=(Fin.addCases a w : Fin (r+(n-b))→ℝ) (j.natAdd r)
      simp only [Fin.addCases_right]
  have ht := split_mass_after t mr (Nat.le_add_right _ _)
  simp only [e,far,hw] at ht
  linarith only [ht,split_mass_after v mr (rb.trans bn)]

/-- The diffuse surrogate denominator compares to the actual elementary
ratio of the original weights, with neither a cap nor normalization on
individual head weights. -/
theorem inverse_original_coefficient_compare {n l r b : ℕ} (hl : 0<l) (lr : l-1≤r)
    (rb : r≤b) (bn : b<n) (v : Fin n→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (normal : massAfter v (l-1)=1)
    (δ A τ B : ℝ) (δp : 0<δ) (Ap : 0≤A) (τp : 0<τ)
    (band : τ≤1-(massAfter v r-massAfter v b))
    (cap : ∀ i : Fin n,b ≤ i.val → v i≤A)
    (E : (l:ℝ)*δ/τ+(l:ℝ)*((l:ℝ)-1)*A*(massAfter v b)/(2*τ^2)≤B)
    (hB : B<1) :
    let a (i : Fin r) := v ⟨i.val,by have := i.isLt; omega⟩
    let s := massAfter v b+δ
    trialCoefficientAt a s l/trialCoefficientAt a s (l-1)≤
      (elementary v l/elementary v (l-1))/(1-B) := by
  obtain ⟨P,_,order,sw,_,full⟩ := prefix_then_far_list rb bn.le v vp ord
  let a (i : Fin r) := v ⟨i.val,by have := i.isLt; omega⟩
  let w (j : Fin (n-b)) := v ⟨b+j.val,by have := j.isLt; omega⟩
  let u (j : Fin (b-r)) := v (P (.inr j))
  let t : Fin (r+(n-b))→ℝ := Fin.addCases a w
  have tr : l-1<r+(n-b) := by omega
  have lt : l≤r+(n-b) := by omega
  have tm : massAfter t (l-1)=1-(massAfter v r-massAfter v b) := by
    rw [retained_mass_after_strip lr rb bn.le v a (fun _ => rfl) w sw,normal]
  have ep (i : Fin (r+(n-b))) : 0<t i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [t,Fin.addCases_left] using vp _
    · intro j
      simpa only [t,Fin.addCases_right] using vp _
  have low (I : Finset (Fin (r+(n-b)))) (hI : I.card<l) : τ≤∑ i∈Iᶜ,t i := by
    have z := retained_sorted_tail_floor tr t (fun i => (ep i).le) order I (by omega)
    exact (band.trans_eq tm.symm).trans z
  have e : (l:ℝ)*δ/τ+(l:ℝ)*((l:ℝ)-1)*A*(∑ i,w i)/(2*τ^2)≤B := by rw [sw]; exact E
  have result := inverse_dust_ratio_bound hl lt a (fun _ => vp _) w (fun _ => vp _)
    (List.ofFn u) (List.forall_mem_ofFn_iff.mpr (fun _ => vp _)) δ τ A δp τp Ap
    (fun i => cap _ (by dsimp [w]; omega)) low B e hB
  dsimp only at result
  rw [sw,full l,full (l-1)] at result
  exact result

#print axioms retained_sorted_tail_floor
#print axioms prefix_then_far_list
#print axioms retained_mass_after_strip
#print axioms inverse_original_coefficient_compare

end
end VolumePaper.FixedEnd
