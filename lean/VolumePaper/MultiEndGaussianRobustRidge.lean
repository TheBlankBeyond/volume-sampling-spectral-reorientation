import VolumePaper.MultiEndGaussianNestedMinors
import VolumePaper.MultiEndKernelRidgeBudget

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators RealInnerProductSpace

/-- After the Gaussian construction and physical whitening, each nested
kernel satisfies the full ridge budget for every head cap and noise floor.
Both may be chosen after the frame. -/
theorem gaussian_robust_ridge_frame {t h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*Real.sqrt (2*t:ℕ)≤h) :
    ∃U : RMat (4*t) t,Parseval U ∧ ∀p : GaussianNestedPair t,
      let E := p.val.1
      let D := p.val.2
      let v := t-E.card
      ∃P : RMat t v,Parseval P ∧ U.submatrix (fun j : E => j.val) id*P=0 ∧
        let M := U.submatrix (fun i => (D.equivFin.symm i).val) id*P
        ∀L η B : ℝ,0<L → 0<η → (L⁻¹ • (1 : Square v)+η⁻¹ • (Mᵀ*M))⁻¹.trace≤B →
          ((t:ℝ)/128*η)*((v:ℝ)-h-B*L⁻¹) ≤ (7/2:ℝ)*B*((D.card:ℝ)-v+h+B*L⁻¹) := by
  classical
  obtain ⟨x,whiten,tests⟩ := gaussian_nested_minor_witness ht hp size
  let W := (rawColumns x)ᵀ
  have cp : 0<(t:ℝ)/128 := by
    have z : (4:ℝ)≤t := by exact_mod_cast ht
    linarith
  have strong : (Wᵀ*W-((t:ℝ)/128) • (1 : Square t)).PosDef := by
    have h := (Matrix.PosDef.one.smul cp).add_posSemidef whiten
    convert h using 1
    dsimp [W]
    rw [transpose_transpose,show (t:ℝ)/64=t/128+t/128 by ring,add_smul]
    abel
  obtain ⟨T,ut,par,_⟩ := whitening W cp strong
  refine ⟨W*T,par,?_⟩
  intro p
  let E := p.val.1
  let D := p.val.2
  let enumE (j : Fin E.card) := (E.equivFin.symm j).val
  let enumD (j : Fin D.card) := (D.equivFin.symm j).val
  obtain ⟨g,ort,_,null,minors⟩ := tests p
  let V := rawColumns g
  let A := W.submatrix enumE id
  let B := W.submatrix enumD id
  have evalg (w : Fin t→ℝ) (j) :
      (∑i,w i*V i j)=inner ℝ (g j) (WithLp.toLp 2 w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,V,rawColumns]
  have pv : Parseval V := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑q,V q i*V q j)=_
    rw [evalg]
    have eq : WithLp.toLp 2 (fun q => V q i)=g i := rfl
    rw [eq,orthonormal_iff_ite.mp ort]
    simp [Matrix.one_apply,eq_comm]
  have kill : A*V=0 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑q,x (enumE i) q*V q j)=0
    rw [evalg]
    exact null j _ (E.equivFin.symm i).property
  have m : B*V=(fun i j => inner ℝ (g j) (x (enumD i)) : RMat D.card _) := by
    ext i j
    exact evalg _ _
  rw [←m] at minors
  let Y := B*V
  have fit : t-E.card≤D.card := by have := p.property.2.2; dsimp [E,D]; omega
  let i₀ (i : Fin (t-E.card)) : (univ : Finset (Fin (t-E.card))) := ⟨i,mem_univ _⟩
  have full := (minors univ).1.submatrix (e:=i₀) (fun i j eq => congrArg Subtype.val eq)
  change (Yᵀ*Y).PosDef at full
  obtain ⟨S,su,pp,gap⟩ := kernel_whitening_factor W T ut par cp strong V pv
  let P := (T⁻¹*V)*S
  have cancel {a : ℕ} (N : RMat a t) : (N*T)*P=(N*V)*S := by
    dsimp only [P]
    have right := mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp ut)
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc T T⁻¹,right,Matrix.one_mul]
  refine ⟨P,pp,?_,?_⟩
  · have zz : (A*T)*P=0 := by rw [cancel,kill,Matrix.zero_mul]
    ext j i
    have hz := congrFun (congrFun zz (E.equivFin j)) i
    simpa only [A,enumE,Matrix.mul_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using hz
  · dsimp only
    intro L η H lp np pay
    change (L⁻¹ • 1 + η⁻¹ • (((B*T)*P)ᵀ*((B*T)*P)))⁻¹.trace≤H at pay
    rw [cancel] at pay
    exact nested_ridge_budget fit hp Y full S su cp gap.posSemidef
      (fun J => (minors J).2) lp np pay

#print axioms gaussian_robust_ridge_frame
end VolumePaper.MultiEnd
