import VolumePaper.FixedEndBoundedLaws

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

private def directWord {r k : ℕ} (D : Square r) (X : RMat k r) : EReal :=
  let M := D+Xᵀ*X
  if M.PosDef then (M⁻¹.trace:EReal) else ⊤

/-- Any scalar payoff on a repeated observation tuple, optimized over
isotropic laws whose support size lies in the specified set. -/
def supportGame {r k : ℕ} (F : RMat k r → EReal) (N : Set ℕ) : EReal :=
  sSup {z | ∃ (m : ℕ) (p : Fin m → ℝ) (W : RMat m r), m∈N ∧ Isotropic p W ∧
    z=⨅ f : Fin k → Fin m, F (W.submatrix f id)}

private theorem supportGame_mono {r k : ℕ} (F : RMat k r → EReal) {P Q : Set ℕ} (h : P⊆Q) :
    supportGame F P≤supportGame F Q := by
  apply sSup_le_sSup
  rintro z ⟨m,p,W,hm,hi,hz⟩
  exact ⟨m,p,W,h hm,hi,hz⟩

/-- The inverse-law support reduction for arbitrary observation payoffs,
in particular tr(sI+XAXᵀ)⁻¹ in the inverse game of Theorem 11.1. -/
theorem inverse_support_game {r k : ℕ} (hr : 0<r) (F : RMat k r → EReal) :
    supportGame F Set.univ=supportGame F (Set.Iic ((r+1).choose 2+1)) := by
  apply le_antisymm _ (supportGame_mono F (Set.subset_univ _))
  apply sSup_le
  rintro z ⟨m,p,W,_,hp,rfl⟩
  obtain ⟨s,e,q,hs,hq⟩ := (bounded_isotropic_laws hr p W hp).2
  let V := W.submatrix e id
  refine le_trans (b := ⨅ f : Fin k → Fin s, F (V.submatrix f id)) ?_ (le_sSup ⟨s,q,V,hs,hq,rfl⟩)
  apply le_iInf
  intro f
  exact iInf_le (fun t : Fin k → Fin m => F (W.submatrix t id)) (e ∘ f)

private theorem direct_contract {r k : ℕ} (D : Square r) (X : RMat k r) {P : ℝ}
    (hP : 0≤P) (h1 : P≤1) : directWord D X≤directWord D (Real.sqrt P • X) := by
  let L := D+(Real.sqrt P • X)ᵀ*(Real.sqrt P • X)
  let M := D+Xᵀ*X
  have gap : (M-L).PosSemidef := by
    have eq : M-L=(1-P) • (Xᵀ*X) := by
      simp only [M,L,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,←pow_two,
        Real.sq_sqrt hP,sub_smul,one_smul]
      abel
    rw [eq]
    exact (Matrix.posSemidef_conjTranspose_mul_self X).smul (sub_nonneg.mpr h1)
  by_cases hL : L.PosDef
  · have hM : M.PosDef := by convert hL.add_posSemidef gap using 1; abel
    change (if M.PosDef then (M⁻¹.trace:EReal) else ⊤) ≤ (if L.PosDef then (L⁻¹.trace:EReal) else ⊤)
    rw [if_pos hM,if_pos hL]
    exact EReal.coe_le_coe_iff.mpr (PairEnd.trace_inv_antitone M L hM hL gap)
  · change _ ≤ (if L.PosDef then (L⁻¹.trace:EReal) else ⊤)
    rw [if_neg hL]
    exact le_top

/-- The direct finite-law design supremum with singular words valued at
infinity is unchanged by restricting ordinary support to r(r+1)/2. -/
theorem direct_support_game {r k : ℕ} (hr : 0<r) (D : Square r) :
    extendedDesign k D =
      supportGame (fun X : RMat k r =>
        let M := D+Xᵀ*X
        if M.PosDef then (M⁻¹.trace:EReal) else ⊤) (Set.Iic ((r+1).choose 2)) := by
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨m,p,W,hp,rfl⟩
    obtain ⟨s,e,q,P,hs,hP,h1,hq⟩ := (bounded_isotropic_laws hr p W hp).1
    let V : RMat s r := fun j a => Real.sqrt P*W (e j) a
    refine le_trans (b := ⨅ f : Fin k → Fin s, directWord D (V.submatrix f id)) ?_
      (le_sSup ⟨s,q,V,hs,hq,rfl⟩)
    apply le_iInf
    intro f
    change (⨅ t : Fin k → Fin m, directWord D (W.submatrix t id))≤_
    exact (iInf_le (fun t : Fin k → Fin m => directWord D (W.submatrix t id)) (e ∘ f)).trans
      (direct_contract D _ hP.le h1)
  · apply sSup_le
    rintro z ⟨m,p,W,_,hp,rfl⟩
    exact le_sSup ⟨m,p,W,hp,rfl⟩

end
end VolumePaper.FixedEnd
