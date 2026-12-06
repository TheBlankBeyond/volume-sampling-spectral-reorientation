import VolumePaper.MultiEndOrder
import VolumePaper.DesignRounding
import VolumePaper.UniversalNumerical

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators

/-- Positive rescaling preserves the actual maximin after its corresponding
linear rescaling of every physical Schur error. -/
theorem positive_game_scale {n k : ℕ} (hk : k≤n) (v : Fin n → ℝ) (hv : ∀i,0<v i)
    {c : ℝ} (hc : 0<c) : x (fun i => c*v i) k=c*x v k := by
  classical
  have lower (w : Fin n → ℝ) (hw : ∀i,0<w i) (s : ℝ) (hs : 0<s) :
      x w k≤x (fun i => s*w i) k/s := by
    conv_lhs => unfold x
    apply csSup_le
    · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
    rintro _ ⟨O,hO,rfl⟩
    let K := orientation w O
    let S := {a : ℝ | ∃ I : Finset (Fin n), I.card=k ∧ a=residual K I}
    have hK := orientation_posDef w hw O hO
    have bb : S.Finite := (Set.finite_range (residual K)).subset (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
    change sInf S ≤ x (fun i => s*w i) k/s
    apply (le_div_iff₀ hs).mpr
    apply x_lower_of_orientation hk (fun i => s*w i) (fun _ => mul_pos hs (hw _)) O hO
    intro I hI
    have low := csInf_le bb.bddBelow (show residual K I ∈ S from ⟨I,hI,rfl⟩)
    have ds : diagonal (fun i => s*w i)=s • diagonal w := by
      ext i j; by_cases e : i=j <;> simp [e]
    have os : orientation (fun i => s*w i) O=s • K := by
      rw [orientation,ds,Matrix.mul_smul,Matrix.smul_mul]; rfl
    rw [os]
    change sInf S*s ≤ (principal (s • K)⁻¹ Iᶜ)⁻¹.trace
    rw [inv_smul_real K hs.ne' hK.det_pos.ne']
    change sInf S*s ≤ (s⁻¹ • principal K⁻¹ Iᶜ)⁻¹.trace
    have hJ : (principal K⁻¹ Iᶜ).PosDef := hK.inv.submatrix (Subtype.val_injective (p:=fun i=>i∈Iᶜ))
    rw [inv_smul_real (principal K⁻¹ Iᶜ) (inv_ne_zero hs.ne') hJ.det_pos.ne',inv_inv,trace_smul,smul_eq_mul,mul_comm s]
    exact mul_le_mul_of_nonneg_right low hs.le
  apply le_antisymm
  · have bound := lower (fun i => c*v i) (fun i => mul_pos hc (hv i)) c⁻¹ (inv_pos.mpr hc)
    simpa [←mul_assoc,hc.ne',div_eq_mul_inv,mul_comm] using bound
  · simpa only [mul_comm] using (le_div_iff₀ hc).mp (lower v hv c hc)

/-- Any positive finite spectrum has an ordered representative with equal
adjacent elementary symmetric functions and precisely the same physical
performance ratio. -/
theorem normalized_sorted_representative {n k : ℕ} (hk : k<n)
    (v : Fin n → ℝ) (hv : ∀i,0<v i) :
    ∃ w : Fin n → ℝ,(∀i,0<w i) ∧ Antitone w ∧
      elementary w (k+1)=elementary w k ∧ rho w k=rho v k := by
  classical
  let σ := Tuple.sort (fun i => -v i)
  let z := v ∘ σ
  have hz i : 0<z i := hv _
  have sz : Antitone z := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i=> -v i) h)
  have e0 : 0<elementary z k := universal_elementary_positive hk.le z hz
  have e1 : 0<elementary z (k+1) := universal_elementary_positive (by omega) z hz
  let c := elementary z k/elementary z (k+1)
  have cp : 0<c := div_pos e0 e1
  let w (i : Fin n) := c*z i
  have perm (s : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (ht : ∀i,0<t i) :
      x (t ∘ s) k ≤ x t k := by
    let e := (@finSumFinEquiv n 0).trans s
    exact prefix_subgame (k:=k) (a:=0) hk.le rfl e t ht
  have xt : x z k=x v k := le_antisymm (perm σ v hv) (by
    have back := perm σ.symm z hz
    simpa [z,Function.comp_def] using back)
  have yt : y z k=y v k := by simp [y,z,universal_elementary_permute]
  refine ⟨w,fun i => mul_pos cp (hz i),fun _ _ le => mul_le_mul_of_nonneg_left (sz le) cp.le,?_,?_⟩
  · rw [show w=(fun i => c*z i) from rfl,universal_elementary_scale,universal_elementary_scale,pow_succ]
    dsimp only [c]
    field_simp
  · have yw : y w k=c*y z k := by
      rw [y,show w=(fun i => c*z i) from rfl,universal_elementary_scale,universal_elementary_scale,pow_succ,y]
      field_simp
    rw [rho,show x w k=c*x z k from positive_game_scale hk.le z hz cp,yw,xt,yt]
    unfold rho
    field_simp

#print axioms positive_game_scale
#print axioms normalized_sorted_representative
end VolumePaper.MultiEnd
