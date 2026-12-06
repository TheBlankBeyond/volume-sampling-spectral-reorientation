import VolumePaper.MultiEndGaussianSharpNested
import VolumePaper.MultiEndKernelWhitening

namespace VolumePaper.MultiEnd
open Module Finset Matrix VolumePaper.Model VolumePaper.Design
open scoped BigOperators RealInnerProductSpace

/-- A single Parseval frame on 4t physical rows has the second rough
near-square inverse-trace estimate for *every* nested index pair.
The finite whitening coefficient is 9/10. -/
theorem sharp_robust_physical_frame {t h : ℕ} (ht : 6400≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) :
    ∃U : RMat (4*t) t,Parseval U ∧ ∀p : GaussianNestedPair t,
      let E := p.val.1
      let D := p.val.2
      let v := t-E.card
      ∃P : RMat t v,Parseval P ∧ U.submatrix (fun j : E => j.val) id*P=0 ∧
        let M := U.submatrix (fun i => (D.equivFin.symm i).val) id*P
        (Mᵀ*M).PosDef ∧
          ((9/10:ℝ)*t)*((v-h:ℕ)/((7/2:ℝ)*(D.card-v+h:ℕ)))≤(Mᵀ*M)⁻¹.trace := by
  classical
  obtain ⟨x,whiten,tests⟩ := sharp_nested_raw_witness ht hp size
  let W := (rawColumns x)ᵀ
  have cp : 0<(9/10:ℝ)*t := by
    have z : (4:ℝ)≤t := by exact_mod_cast (by omega : 4≤t)
    linarith
  have strong : (Wᵀ*W-((9/10:ℝ)*t) • (1 : Square t)).PosDef := by simpa [W] using whiten
  obtain ⟨T,ut,par,compress⟩ := whitening_on_kernel W cp strong
  refine ⟨W*T,par,?_⟩
  intro p
  let E := p.val.1
  let D := p.val.2
  let enumE (j : Fin E.card) := (E.equivFin.symm j).val
  let enumD (j : Fin D.card) := (D.equivFin.symm j).val
  obtain ⟨g,ort,_,null,gram,cost⟩ := tests p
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
  rw [←m] at gram cost
  obtain ⟨P,pP,zero,pd,low⟩ := compress A B V pv kill gram
  have tr := (mul_le_mul_of_nonneg_left cost cp.le).trans low
  refine ⟨P,pP,?_,pd,tr⟩
  ext j i
  have hz := congrFun (congrFun zero (E.equivFin j)) i
  simpa only [A,enumE,Matrix.mul_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply] using hz

#print axioms sharp_robust_physical_frame
end VolumePaper.MultiEnd
