import VolumePaper.FixedEndPlanarRounding
import VolumePaper.FixedEndPlanarGame
import VolumePaper.FixedEndSupportGames
import VolumePaper.PlanarEndCounts

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- Realize any nonnegative integer counts of mass k as an ordered k-word. -/
theorem realize_word_counts {m k : ℕ} (c : Fin m → ℕ) (hc : ∑ i,c i=k) :
    ∃ f : Fin k → Fin m, wordCount f=c := by
  let e : Fin k ≃ (Σ i, Fin (c i)) := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  refine ⟨fun t => (e t).1,?_⟩
  funext j
  have eq := e.sum_comp (fun s => if s.1=j then 1 else 0 : (Σ i,Fin (c i)) → ℕ)
  change (∑ t,if (e t).1=j then (1:ℕ) else 0)=∑ s : (Σ i,Fin (c i)),if s.1=j then 1 else 0 at eq
  rw [sum_boole] at eq
  change (univ.filter (fun t => (e t).1=j)).card=c j
  simp only [Nat.cast_id] at eq
  rw [eq,Fintype.sum_sigma,Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

/-- An explicit ordered nonsingular design at the sharp bound for any
three labelled vectors admitting identity as a convex combination. -/
theorem planar_three_words_upper {k : ℕ} (hk : 2≤k) (W : RMat 3 2) (p : Fin 3 → ℝ)
    (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1) (hi : planarMoment W p=1) :
    ∃ f : Fin k → Fin 3, let X := W.submatrix f id
      (Xᵀ*X).PosDef ∧ (Xᵀ*X)⁻¹.trace≤2*(k:ℝ)/((k:ℝ)^2-1) := by
  obtain ⟨q,hq,qm,best,pd,trace⟩ := optimal_planar_covariance W p hp hm hi
  have all : ∃ (w : Fin 3 → ℝ) (h : Fin 3 → Fin 3 → ℕ) (s : ℝ), s^2≤1 ∧
      (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∀ j,(∑ i,h j i)=k) ∧
      ∀ i j,(h j i:ℝ)=(k:ℝ)*q i+s*((if i=j then 1 else 0)-w i) := by
    rcases PlanarSpikeEnd.planar_unbiased_counts k q hq qm with ⟨c,hc,hh⟩ | ⟨w,h,s,hs,hw,hm,hh,he⟩
    · exact ⟨q,fun _ => c,0,by norm_num,hq,qm,fun _ => hc,fun i _ => by simpa using hh i⟩
    · exact ⟨w,h,s,hs.le,hw,hm,hh,he⟩
  obtain ⟨w,h,s,hs,hw,wm,mass,rows⟩ := all
  obtain ⟨j,hpd,loss⟩ := planar_rounding_select hk W q w hw wm s hs h rows pd (best w hw wm) trace
  obtain ⟨f,hf⟩ := realize_word_counts (h j) (mass j)
  have gram : (W.submatrix f id)ᵀ*W.submatrix f id=planarMoment W (fun i => (h j i:ℝ)) := by
    rw [word_count_gram,hf,planarMoment,moment_gram]
  exact ⟨f,gram.symm ▸ hpd,gram.symm ▸ loss⟩

/-- The actual finite-law supremum of the extended planar word cost equals
the sharp closed form for every k ≥ 2. -/
theorem planar_design_exact {k : ℕ} (hk : 2≤k) :
    extendedDesign k (0:Square 2)=((2*(k:ℝ)/((k:ℝ)^2-1):ℝ):EReal) := by
  apply le_antisymm _ (planar_design_lower hk)
  rw [direct_support_game (by decide : 0<2)]
  apply sSup_le
  rintro z ⟨m,p,W,hm,hi,rfl⟩
  have h3 : m≤3 := by simpa [Set.mem_Iic,Nat.choose] using hm
  have h0 : 0<m := by
    by_contra! hh
    have E : m=0 := by omega
    subst m
    simpa using hi.mass
  let e := Fin.castLEEmb h3
  let g (j : Fin 3) : Fin m := if h : j.val<m then ⟨j.val,h⟩ else ⟨0,h0⟩
  have ge (j : Fin m) : g (e j)=j := by apply Fin.ext; simp [g,e,j.isLt]
  let V : RMat 3 2 := fun j => W (g j)
  let P (j : Fin 3) := ∑ i : Fin m,if j=e i then p i else 0
  have pn j : 0≤P j := sum_nonneg (fun i _ => by split_ifs; exacts [(hi.positive i).le,le_rfl])
  have pm : ∑ j,P j=1 := by
    rw [show (∑ j,P j)=∑ i,∑ j : Fin 3,if j=e i then p i else 0 from sum_comm]
    simpa using hi.mass
  have pi : planarMoment V P=1 := by
    unfold planarMoment P
    simp only [sum_smul,ite_smul,zero_smul]
    rw [sum_comm]
    simpa [V,ge] using hi.moment
  obtain ⟨f,pd,loss⟩ := planar_three_words_upper hk V P pn pm pi
  refine (iInf_le _ (g ∘ f)).trans ?_
  let X := V.submatrix f id
  change (if (0+Xᵀ*X).PosDef then ((0+Xᵀ*X)⁻¹.trace:EReal) else ⊤)≤_
  rw [zero_add,if_pos pd,EReal.coe_le_coe_iff]
  exact loss

end
end VolumePaper.FixedEnd
