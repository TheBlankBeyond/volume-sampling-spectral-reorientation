import VolumePaper.MultiEndFiniteScreen
import VolumePaper.DiffuseMean

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators

/-- A marked (k+1)-subset contains k+1 labels. The sum of the reciprocals
of its selected weights has expectation (n-k)e_k/e_{k+1}. -/
theorem marked_deletion_probabilities {n k : ℕ} (hk : k<n) (v : Fin n → ℝ) (hv : ∀i,0<v i) :
    ∃ p : Fin n → ℝ,(∀i,0≤p i ∧ p i≤1) ∧ (∑i,p i)=(k+1:ℝ) ∧
      ∑i,p i/v i=(n-k:ℕ)*elementary v k/elementary v (k+1) := by
  classical
  have missing (r : ℕ) : ∑i,espOn v (univ.erase i) r=(n-r:ℕ)*elementary v r := by
    have sets (i : Fin n) : (univ.erase i).powersetCard r=(univ.powersetCard r).filter (fun I=>i∉I) := by
      ext I
      simp only [mem_powersetCard,mem_filter,subset_univ,true_and]
      exact ⟨fun ⟨h,c⟩ => ⟨c,fun yes=>notMem_erase i _ (h yes)⟩,
        fun ⟨c,no⟩ => ⟨fun j hj => mem_erase.mpr ⟨fun e=>no (e ▸ hj),mem_univ _⟩,c⟩⟩
    simp_rw [espOn,sets,sum_filter]
    rw [sum_comm]
    unfold elementary
    rw [mul_sum]
    apply sum_congr rfl
    intro I hI
    rw [←sum_filter]
    simp [show (univ.filter (fun i : Fin n => i∉I))=Iᶜ by ext; simp,card_compl,(mem_powersetCard.mp hI).2]
  let Z := elementary v (k+1)
  let W (i : Fin n) (r : ℕ) := espOn v (univ.erase i) r
  let p (i : Fin n) := v i*W i k/Z
  have zp : 0<Z := universal_elementary_positive (by omega) v hv
  have wn (i r) : 0≤W i r := sum_nonneg (fun I _=>prod_nonneg (fun j _=>(hv j).le))
  have decomp i : Z=W i (k+1)+v i*W i k := by
    simpa [Z,W,espOn,elementary] using esp_insert v (notMem_erase i univ) k
  refine ⟨p,fun i=>⟨div_nonneg (mul_nonneg (hv _).le (wn _ _)) zp.le,
    (div_le_one zp).mpr (by linarith only [decomp i,wn i (k+1)])⟩,?_,?_⟩
  · have he i : v i*W i k=Z-W i (k+1) := by linarith only [decomp i]
    simp only [p,←sum_div,he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (div_eq_iff zp.ne').mpr
    have cnt := missing (k+1)
    change (∑i,W i (k+1))=(n-(k+1):ℕ)*Z at cnt
    rw [cnt,Nat.cast_sub (by omega)]
    push_cast; ring
  · have he i : p i/v i=W i k/Z := by dsimp [p]; field_simp [(hv i).ne']
    simp only [he,←sum_div,W,missing,Z]

/-- The k+1 largest eigenvalues form a codimension-one prefix whose
reciprocal sum is bounded by the full expected deletion mass. In
particular 1/m is a uniform floor on the original positive-spectrum game. -/
theorem elementary_omission_floor {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) : 1/(m:ℝ)≤rho v k := by
  classical
  obtain ⟨w,hw,hs,norm,ratio⟩ := normalized_sorted_representative (by omega : k<k+m) v hv
  let e := (@finSumFinEquiv (k+1) (m-1)).trans (finCongr (by omega : (k+1)+(m-1)=k+m))
  let z (i : Fin (k+1)) := w (e (.inl i))
  let S := ∑i,(z i)⁻¹
  let last : Fin (k+1) := ⟨k,by omega⟩
  let a := (z last)⁻¹
  have sp : 0<S := sum_pos (fun i _ => inv_pos.mpr (hw _)) (univ_nonempty)
  have ep : 0<elementary w k := universal_elementary_positive (by omega) w hw
  obtain ⟨p,prob,total,del⟩ := marked_deletion_probabilities (by omega : k<k+m) w hw
  have small : S≤m := by
    have hh (i : Fin (k+1)) : (z i)⁻¹≤a := by
      apply inv_anti₀ (hw _)
      apply hs
      change i.val≤k
      have := i.isLt; omega
    have ht (i : Fin (m-1)) : a≤(w (e (.inr i)))⁻¹ := by
      apply inv_anti₀ (hw _)
      apply hs
      change k≤k+1+i.val
      omega
    have above := sum_le_sum (s:=univ) (fun (i : Fin (k+1)) _ =>
      mul_le_mul_of_nonneg_left (hh i) (sub_nonneg.mpr (prob (e (.inl i))).2))
    have below := sum_le_sum (s:=univ) (fun (i : Fin (m-1)) _ =>
      mul_le_mul_of_nonneg_left (ht i) (prob (e (.inr i))).1)
    rw [←sum_mul,sum_sub_distrib] at above
    rw [←sum_mul] at below
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at above
    simp only [sub_mul,one_mul,sum_sub_distrib] at above
    rw [←e.sum_comp p,Fintype.sum_sum_type] at total
    rw [←e.sum_comp (fun j=>p j/w j),Fintype.sum_sum_type,norm,mul_div_cancel_right₀ _ ep.ne',
      show k+m-k=m by omega] at del
    simp only [div_eq_mul_inv] at del
    change ((∑i,p (e (.inl i))*(z i)⁻¹)+_)=(m:ℝ) at del
    change S- _ ≤ _ at above
    have tt := congrArg (fun x : ℝ => x*a) total
    linarith only [above,below,tt,del]
  have P := prefix_subgame (r:=k+1) (a:=m-1) (k:=k) (by omega) (by omega) e w hw
  have h0 := universal_codimension_one (by omega : 2≤k+1) z (fun i=>hw _)
  rw [Nat.add_sub_cancel,rho,div_eq_one_iff_eq (universal_y_positive (by omega) z (fun i=>hw _)).ne'] at h0
  have y0 := universal_y_codimension_one (by omega : 1≤k+1) z (fun i=>hw _)
  rw [Nat.add_sub_cancel] at y0
  change y z k=(S/(k+1:ℕ))⁻¹ at y0
  change x z k≤x w k at P
  rw [h0,y0,inv_div] at P
  have kp : 0<(k+1:ℝ) := by positivity
  rw [←ratio,rho,y,norm,mul_div_cancel_right₀ _ ep.ne']
  apply (le_div_iff₀ kp).mpr
  apply le_trans _ P
  push_cast
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left kp.le sp small

#print axioms marked_deletion_probabilities
#print axioms elementary_omission_floor
end VolumePaper.MultiEnd
