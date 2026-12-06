import VolumePaper.GrowingHeadPoolBasis
import VolumePaper.GrowingHeadSpectralSplit
import VolumePaper.UniversalAttainment

namespace VolumePaper.ExpansionSpectralMean
open Finset Matrix VolumePaper.Model VolumePaper.Design
noncomputable section

theorem growing_head_physical_upper {k m N : ℕ} (hk : 0<k) (hm : 0<m) (hN : k<N)
    (a : Fin (k+m) → ℝ) (ha : ∀ j,0<a j) {A : ℝ} (hA : 0<A)
    (cap : ∀ j : Fin m,a (j.natAdd k)≤A)
    (mass : (∑ j : Fin m,a (j.natAdd k))=1) :
    x a k≤1+beta k*((1+Real.sqrt ((N:ℝ)*A))^2/
      (1-Real.sqrt ((k:ℝ)/(N:ℝ)))^2) := by
  obtain ⟨O,hO,J,_,hx,hmin⟩ := universal_maximin_attained (by omega : k≤k+m) a ha
  let U : RMat (k+m) k := O.submatrix id (Fin.castAdd m)
  let Z : RMat (k+m) m := O.submatrix id (Fin.natAdd k)*diagonal (fun j => Real.sqrt (a (j.natAdd k)))
  let D : Square k := diagonal (fun j => a (j.castAdd m))
  let P : Square m := diagonal (fun j => a (j.natAdd k))
  obtain ⟨hU,orth,hZ,full⟩ := growing_head_spectral_split a ha O hO
  have tr : P.trace=1 := by simpa [P] using mass
  have pD : P.PosDef := posDef_diagonal_iff.mpr (fun j => ha (j.natAdd k))
  have pC : (A • (1 : Square m)-P).PosSemidef := by
    have eq : A • (1 : Square m)-P=diagonal (fun j => A-a (j.natAdd k)) := by
      ext i j
      by_cases eq : i=j <;> simp [P,Matrix.one_apply,eq]
    rw [eq]
    exact posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (cap j))
  have gram (V : RMat (k+m) m) : ∑ i,vecMulVec (V i) (V i)=Vᵀ*V := by
    simpa only [one_smul,diagonal_one,Matrix.mul_one] using moment_gram (fun _ : Fin (k+m) => 1) V
  have parseval : ∑ i,vecMulVec (U i) (U i)=1 := by
    have cov := moment_gram (fun _ : Fin (k+m) => (1:ℝ)) U
    simpa only [one_smul,diagonal_one,Matrix.mul_one,show Uᵀ*U=1 from hU] using cov
  have cov : ∑ i,vecMulVec (Z i) (Z i)=P := (gram Z).trans hZ
  let s := Real.sqrt ((k:ℝ)/(N:ℝ))
  let c := (N:ℝ)*(1-s)
  let M := (1+Real.sqrt ((N:ℝ)*A))^2/(1-s)
  have hp := joint_barrier_parameters hk hN hA
  have s1 : s<1 := hp.2.1
  have Np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have cp : 0<c := mul_pos Np (sub_pos.mpr s1)
  have Mp : 0≤M := div_nonneg (sq_nonneg _) (sub_pos.mpr s1).le
  obtain ⟨p,pn,ps,head,tail⟩ := growing_head_weighted_pool hk hm hN U Z P pD tr parseval cov hA pC
  obtain ⟨I,e,card,invW,cb⟩ := weighted_pool_basis hN U p pn ps cp head
  let f := (Subtype.val : I → Fin (k+m)) ∘ e
  let W := diagonal (fun j => Real.sqrt (p (f j)))*U.submatrix f id
  have capZ : (M • (1 : Square m)-Zᵀ*diagonal p*Z).PosSemidef := by
    have tl : (M • (1 : Square m)-weightedPoolMoment Z p).PosSemidef := tail.posSemidef
    rw [pool_moment_gram] at tl
    exact tl
  have hR := weighted_selected_residual (orientation a O) (VolumePaper.PairTail.orientation_posDef _ ha _ hO)
    U hU Z D full orth I e p Mp capZ pn invW
  have t : (Z*Zᵀ).trace=1 := by rw [trace_mul_comm,hZ,tr]
  rw [t] at hR
  rw [hx]
  refine (hmin I card).trans (hR.trans ?_)
  have u : M*(W*Wᵀ)⁻¹.trace ≤ M*((N:ℝ)*beta k/c) := by
    apply mul_le_mul_of_nonneg_left _ Mp
    apply (le_div_iff₀ cp).mpr
    rw [mul_comm]
    exact cb
  apply add_le_add (le_refl _) (u.trans_eq ?_)
  dsimp only [M,c,s]
  field_simp [Np.ne',(sub_pos.mpr s1).ne']
  <;> ring

#print axioms growing_head_physical_upper

end
end VolumePaper.ExpansionSpectralMean
