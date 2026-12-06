import VolumePaper.FixedEndChartNormalize
import Mathlib.Algebra.BigOperators.Intervals

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

/-- Clip all adjacent inverse ratios while leaving the pivot equal to
one. Every normalized chart coordinate moves by at most the clipping
threshold, even when many adjacent ratios change. -/
theorem chart_adjacent_clip {n k : ℕ} (kn : k<n)
    (v : Fin n→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (δ : ℝ) (δp : 0<δ) (δ1 : δ≤1) :
    let H := matchedPositions (Fin.castLEEmb kn.le)
    let p : Fin n := ⟨k,kn⟩
    let w (i : Fin n) := if i∈H then v p/v i else v i/v p
    ∃ u ∈ positiveChart H p,
      (∀ i,|u i-w i|≤δ) ∧
      ∀ (i : ℕ) (h : i+1<n),
        chartSpectrum H u ⟨i+1,h⟩/chartSpectrum H u ⟨i,by omega⟩=
          max δ (v ⟨i+1,h⟩/v ⟨i,by omega⟩) := by
  let H := matchedPositions (Fin.castLEEmb kn.le)
  let p : Fin n := ⟨k,kn⟩
  let w (i : Fin n) := if i∈H then v p/v i else v i/v p
  let a (j : ℕ) := if h : j<n then v ⟨j,h⟩ else 1
  have ap j : 0<a j := by unfold a; split <;> first | exact vp _ | exact one_pos
  let z j := a (j+1)/a j
  let q j := max δ (z j)
  have zd j : 0<z j := div_pos (ap _) (ap _)
  have qa j : 0<q j := δp.trans_le (le_max_left _ _)
  have z1 j (hj : j+1<n) : z j≤1 := by
    apply (div_le_iff₀ (ap j)).mpr
    simp only [one_mul,a,dif_pos hj,dif_pos (show j<n by omega)]
    exact ord (show (⟨j,by omega⟩ : Fin n)≤⟨j+1,hj⟩ from Nat.le_succ _)
  have q1 j (hj : j+1<n) : q j≤1 := max_le δ1 (z1 j hj)
  let path (i : Fin n) := Ico (min i.val k) (max i.val k)
  have path_bound i j (hj : j∈path i) : j+1<n := by
    simp only [path,mem_Ico] at hj
    have ii := i.isLt
    omega
  let u i := ∏ j∈path i,q j
  have up i : 0<u i := prod_pos (fun j _ => qa j)
  have up1 i : u i≤1 := prod_le_one (fun j _ => (qa j).le) (fun j hj => q1 j (path_bound i j hj))
  have hpath (i : Fin n) (hm : i∈H) : path i=Ico i.val k := by
    have hi : i.val<k := (mem_initial_heads _ _).mp hm
    simp [path,min_eq_left hi.le,max_eq_right hi.le]
  have tpath (i : Fin n) (hm : i∉H) : path i=Ico k i.val := by
    have hi : k ≤ i.val := Nat.le_of_not_gt (fun q => hm ((mem_initial_heads _ _).mpr q))
    simp [path,min_eq_right hi,max_eq_left hi]
  have pivot : u p=1 := by simp [u,path,p]
  have chart : u∈positiveChart H p := by
    refine ⟨⟨⟨fun i => (up i).le,up1⟩,pivot,?_,?_⟩,up⟩
    · intro i j hi hj e
      apply prod_le_prod_of_subset_of_le_one _ (fun w _ => (qa w).le)
        (fun w hw _ => q1 w (path_bound i w hw))
      rw [hpath i hi,hpath j hj]
      intro m hm
      simp only [mem_Ico] at hm ⊢
      exact ⟨(show i.val≤j.val from e).trans hm.1,hm.2⟩
    · intro i j hi hj e
      apply prod_le_prod_of_subset_of_le_one _ (fun w _ => (qa w).le)
        (fun w hw _ => q1 w (path_bound j w hw))
      rw [tpath i hi,tpath j hj]
      intro m hm
      simp only [mem_Ico] at hm ⊢
      exact ⟨hm.1,hm.2.trans_le (show i.val≤j.val from e)⟩
  have tel {m N : ℕ} (mn : m≤N) : (∏ j∈Ico m N,z j)=a N/a m := by
    induction N, mn using Nat.le_induction with
    | base => simp [(ap m).ne']
    | succ N h ih =>
      rw [prod_Ico_succ_top h,ih]
      dsimp only [z]
      field_simp [(ap m).ne',(ap N).ne'] <;> ring
  have base (i : Fin n) : (∏ j∈path i,z j)=w i := by
    by_cases h : i∈H
    · have hi : i.val<k := (mem_initial_heads _ _).mp h
      rw [hpath i h,tel hi.le]
      simp [a,p,w,h,kn,i.isLt]
    · have hi : k ≤ i.val := Nat.le_of_not_gt (fun q => h ((mem_initial_heads _ _).mpr q))
      rw [tpath i h,tel hi]
      simp [a,p,w,h,kn,i.isLt]
  refine ⟨u,chart,?_,?_⟩
  · intro i
    change |u i-w i|≤δ
    rw [←base i]
    have ⟨lo,hi⟩ := clipped_coordinate (path i) z
      (fun j hj => ⟨(zd j).le,z1 j (path_bound i j hj)⟩) δp.le δ1
    rw [abs_of_nonneg lo]
    exact hi
  · intro i hi
    let j : Fin n := ⟨i,by omega⟩
    let j' : Fin n := ⟨i+1,hi⟩
    have ez : q i=max δ (v j'/v j) := by
      unfold q z
      simp [a,hi,show i<n by omega,j,j']
    have p' : 0<u j' := up j'
    have jp : 0<u j := up j
    rw [←ez]
    change chartSpectrum H u j'/chartSpectrum H u j=q i
    by_cases l : i<k
    · have jh : j∈H := (mem_initial_heads _ _).mpr l
      have lw : u j=q i*u j' := by
        unfold u
        rw [hpath j jh]
        change (∏ m∈Ico i k,q m)=q i*∏ m∈path j',q m
        rw [prod_eq_prod_Ico_succ_bot l]
        have e : min (i+1) k=i+1 := min_eq_left (by omega)
        have e' : max (i+1) k=k := max_eq_right (by omega)
        simp [path,j',e,e',mul_comm]
      by_cases l' : i+1<k
      · have j'h : j'∈H := (mem_initial_heads _ _).mpr l'
        simp only [chartSpectrum,if_pos jh,if_pos j'h,lw]
        field_simp [jp.ne',p'.ne',(qa i).ne'] <;> ring
      · have j'e : j'=p := Fin.ext (by dsimp [j',p]; omega)
        have j'n : j'∉H := fun hh => l' ((mem_initial_heads _ _).mp hh)
        simp only [chartSpectrum,if_pos jh,if_neg j'n,lw,j'e,pivot,mul_one]
        simp
    · have jn : j∉H := fun q => l ((mem_initial_heads _ _).mp q)
      have j'n : j'∉H := fun q => l (by have z : i+1<k := (mem_initial_heads _ _).mp q; omega)
      have ueq : u j'=u j*q i := by
        unfold u
        rw [tpath j jn,tpath j' j'n]
        exact prod_Ico_succ_top (by omega) q
      simp only [chartSpectrum,if_neg jn,if_neg j'n,ueq]
      field_simp [jp.ne']

#print axioms chart_adjacent_clip

end
end VolumePaper.FixedEnd
