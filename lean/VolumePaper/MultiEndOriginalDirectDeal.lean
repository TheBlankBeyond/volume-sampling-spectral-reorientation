import VolumePaper.MultiEndDirectSpectralLabels

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

/-- Allocation of every original positive tail coordinate. The row
subtype is the first index of the product labels in the signal block. -/
structure DirectSpectralDeal (r b N d m y : ℕ) (v : Fin (r+m)→ℝ) (w : Fin m→ℝ) (c : ℝ) where
  axes : (Fin r⊕Fin b)≃Fin N
  pile : Fin ((d+1)*N)→ℕ
  z : Fin y≃(Σi,Fin (pile i))
  f : (Fin ((d+1)*N)⊕(Σi,Fin (pile i)))≃Fin (r+m)
  wB : Fin b→ℝ
  wC : Fin d→Fin N→ℝ
  wD : ∀i,Fin (pile i)→ℝ
  lo : ℝ
  head (i : Fin r) : f (.inl (finProdFinEquiv (0,axes (.inl i))))=i.castAdd m
  bridge (i : Fin b) : wB i≤v (f (.inl (finProdFinEquiv (0,axes (.inr i)))))
  contrast (a : Fin d) (i : Fin N) : wC a i≤v (f (.inl (finProdFinEquiv (a.succ,i))))
  fine (i) (j : Fin (pile i)) : wD i j≤v (f (.inr ⟨i,j⟩))
  bpos (i) : 0<wB i
  cpos (a i) : 0<wC a i
  dpos (i j) : 0<wD i j
  bcap (i) : wB i≤c
  ccap (a i) : wC a i≤c
  dcap (i j) : wD i j≤extendedTail w (b+N*d)
  overflow_nonneg : 0≤extendedTail w (b+N*d)
  overflow_cap : extendedTail w (b+N*d)≤c
  spread (a) : lo≤∑i,wC a i
  spread' (a) : (∑i,wC a i)≤lo+c
  mass : (∑i,wB i)+(∑a,∑i,wC a i)+(∑i,∑j,wD i j)=∑i,w i
  bridge_mass : (b:ℝ)/m*(∑i,w i)≤∑i,wB i
  fine_mass : (∑i,∑j,wD i j)≤(y:ℝ)*c
  local_lower (i : Fin ((d+1)*N)) : (∑k,∑j,wD k j)-
      min (∑k,∑j,wD k j) ((((d+1)*N:ℕ):ℝ)*extendedTail w (b+N*d))≤
      (((d+1)*N:ℕ):ℝ)*(∑j,wD i j)
  local_upper (i : Fin ((d+1)*N)) : (((d+1)*N:ℕ):ℝ)*(∑j,wD i j)≤
      (∑k,∑j,wD k j)+(((d+1)*N:ℕ):ℝ)*extendedTail w (b+N*d)

theorem original_direct_spectral_deal {r b N d m y : ℕ} (np : 0<N) (mp : 0<m)
    (rb : r+b=N) (sz : b+(N*d+y)=m) (v : Fin (r+m)→ℝ) (w : Fin m→ℝ)
    (wp : ∀j,0<w j) (ord : Antitone w) {c : ℝ} (cap : ∀j,w j≤c)
    (phys : ∀j,w j≤v (j.natAdd r)) : Nonempty (DirectSpectralDeal r b N d m y v w c) := by
  let t := directTailCoordinates sz
  let B (i : Fin b) := w (t (.inl i))
  let C (i : Fin (N*d)) := w (t (.inr (.inl i)))
  let D (i : Fin y) := w (t (.inr (.inr i)))
  let A := extendedTail w (b+N*d)
  let α := finSumFinEquiv.trans (finCongr rb)
  rcases direct_tail_coordinates sz mp w wp ord cap with ⟨decC,decD,az,ac,ad,mass,bmass,dmass⟩
  have cp : 0≤c := (wp ⟨0,mp⟩).le.trans (cap _)
  obtain ⟨sumC,lo,spread⟩ := direct_equal_contrast_deal C decC (fun _=>(wp _).le) cp (fun _=>cap _)
  obtain ⟨p,g,sumD,_,pg⟩ := direct_fine_deal (p:=(d+1)*N) (by positivity) D decD
    (fun _=>(wp _).le) az ad
  obtain ⟨f,head,bridge,contrast,fine⟩ := original_direct_labels α sz p g
  refine ⟨⟨α,p,g.symm,f,B,(fun a i=>C (finProdFinEquiv (i,a))),
    (fun i j=>D (g ⟨i,j⟩)),lo,head,?_,?_,?_,fun _=>wp _,fun _ _=>wp _,fun _ _=>wp _,
    fun _=>cap _,fun _ _=>cap _,fun i j=>ad (g ⟨i,j⟩),az,ac,
    fun a=>(spread a).1,fun a=>(spread a).2,?_,bmass,?_,?_,?_⟩⟩
  · intro i; rw [bridge]; exact phys _
  · intro a i; rw [contrast]; exact phys _
  · intro i j; rw [fine]; exact phys _
  · rw [sumC,sumD];exact mass
  · rw [sumD];exact dmass
  · intro i
    rw [sumD]
    rcases le_total (∑j,D j) ((((d+1)*N:ℕ):ℝ)*A) with le|le
    · rw [min_eq_left le,sub_self]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _=>(wp _).le))
    · rw [min_eq_right le];exact (pg i).1
  · intro i;rw [sumD];exact (pg i).2

#print axioms original_direct_spectral_deal
end
end VolumePaper.MultiEnd
