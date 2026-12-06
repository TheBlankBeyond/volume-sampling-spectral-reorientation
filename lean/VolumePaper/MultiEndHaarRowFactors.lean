import VolumePaper.MultiEndHaarGaussianCompression
import VolumePaper.MultiEndWishartAugmentTransport
import Mathlib.Analysis.Matrix.Spectrum

namespace VolumePaper.MultiEnd
open Matrix Real VolumePaper.Model
open scoped BigOperators

/-- Singular-value coordinates for a fixed full-row-rank observed Haar
minor. The feature isometry is the one applied to the independent
Gaussian array in the conditional whitening calculation. -/
theorem observed_row_factors {q r : ℕ} (X : RMat q r) (pd : (X*Xᵀ).PosDef) :
    ∃(O : Square q) (u : Fin q→ℝ) (V : RMat r q),
      Orthogonal O ∧ (∀i,0<u i) ∧ Parseval V ∧ X=O*diagonal u*Vᵀ := by
  let B := X*Xᵀ
  let O : Square q := pd.isHermitian.eigenvectorUnitary
  let b := pd.isHermitian.eigenvalues
  let u := fun i=>sqrt (b i)
  let D := diagonal u
  let Y := diagonal (fun i=>(u i)⁻¹)
  have up (i) : 0<u i := sqrt_pos.mpr (pd.eigenvalues_pos i)
  have ort : Orthogonal O := Unitary.coe_star_mul_self pd.isHermitian.eigenvectorUnitary
  have ot : Oᵀ*O=1 := ort
  have back : O*Oᵀ=1 := mul_eq_one_comm.mp ot
  have od : Dᵀ=D := diagonal_transpose _
  have oy : Yᵀ=Y := diagonal_transpose _
  have dy : D*Y=1 := by
    dsimp only [D,Y]
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (up _).ne',diagonal_one]
  have yd : Y*D=1 := mul_eq_one_comm.mp dy
  have dd : D*D=diagonal b := by
    dsimp only [D]; rw [diagonal_mul_diagonal]
    congr 1; funext i
    exact Real.mul_self_sqrt (pd.eigenvalues_pos i).le
  have spec : B=O*(D*D)*Oᵀ := by rw [dd]; exact pd.isHermitian.spectral_theorem
  let V := Xᵀ*O*Y
  have vt : Vᵀ=Y*Oᵀ*X := by simp [V,transpose_mul,oy,Matrix.mul_assoc]
  refine ⟨O,u,V,ort,up,?_,?_⟩
  · change Vᵀ*V=1
    rw [vt]
    change (Y*Oᵀ*X)*(Xᵀ*O*Y)=1
    rw [show (Y*Oᵀ*X)*(Xᵀ*O*Y)=Y*(Oᵀ*B*O)*Y by simp [B,Matrix.mul_assoc]]
    have reduce : Oᵀ*B*O=D*D := by
      rw [spec,←Matrix.mul_assoc _ _ Oᵀ,←Matrix.mul_assoc,ot,Matrix.one_mul,
        Matrix.mul_assoc,ot,Matrix.mul_one]
    rw [reduce,←Matrix.mul_assoc,yd,Matrix.one_mul,dy]
  · change X=O*D*Vᵀ
    rw [vt,show O*D*(Y*Oᵀ*X)=O*(D*Y)*Oᵀ*X by simp only [Matrix.mul_assoc],
      dy,Matrix.mul_one,back,Matrix.one_mul]

#print axioms observed_row_factors
end VolumePaper.MultiEnd
