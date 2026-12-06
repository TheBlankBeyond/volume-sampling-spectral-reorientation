import VolumePaper.MultiEndPhysicalProjectedNoise
import VolumePaper.MultiEndFreeEstimator

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- Correlated observation noise with its actual eigenvalues. Every linear
reconstructor pays the weighted Haar trace, even after a free projection
of the signal and regardless of the rank of the observed row map. -/
theorem correlated_direct_estimator_positive {q r v : ℕ} (R : RMat q r)
    (V : RMat r v) (pv : Parseval V) (O : Square q) (ort : Orthogonal O)
    (C : RMat v q) (w : Fin q→ℝ) (wp : ∀i,0<w i) {L u : ℝ}
    (lp : 0<L) (up : 0<u) (cap : ∀i,L⁻¹*w i≤u) :
    let B := Rᵀ*O
    let G := O*diagonal w*Oᵀ
    let P := (1 : Square v)-C*(R*V)
    (∑i,w i*(Bᵀ*B+u • (1 : Square q))⁻¹ i i)+((v:ℝ)-q)*L ≤
      (L • (P*Pᵀ)+C*G*Cᵀ).trace := by
  let b (i : Fin q) := sqrt (w i)
  let S := diagonal b
  let T := diagonal (fun i=>(b i)⁻¹)
  let X := T*Oᵀ*(R*V)
  let Z := C*O*S
  let B := Rᵀ*O
  have ss : S*S=diagonal w := by
    rw [show S*S=diagonal b*diagonal b from rfl,diagonal_mul_diagonal]
    congr 1; funext i; exact (sq (b i)).symm.trans (sq_sqrt (wp i).le)
  have st : S*T=1 := by
    rw [show S*T=diagonal b*diagonal (fun i=>(b i)⁻¹) from rfl,diagonal_mul_diagonal]
    simp [b,(sqrt_pos.mpr (wp _)).ne',diagonal_one]
  have oo : O*Oᵀ=1 := mul_eq_one_comm.mp ort
  have zx : Z*X=C*(R*V) := by
    calc Z*X = C*(O*(S*T)*Oᵀ)*(R*V) := by dsimp [Z,X]; simp only [Matrix.mul_assoc]
         _ = _ := by rw [st,Matrix.mul_one,oo,Matrix.mul_one]
  have zz : Z*Zᵀ=C*(O*diagonal w*Oᵀ)*Cᵀ := by
    rw [←ss]; dsimp only [Z]
    simp only [transpose_mul,show Sᵀ=S from diagonal_transpose _,Matrix.mul_assoc]
  have eq : Xᵀ=Vᵀ*B*T := by
    dsimp only [X,B]
    simp only [transpose_mul,transpose_transpose,show Tᵀ=T from diagonal_transpose _,Matrix.mul_assoc]
  have low := projected_noise_posterior_lower R V pv O w wp (inv_pos.mpr lp) up cap
  change _≤(L⁻¹ • (1 : Square v)+(Vᵀ*B*T)*(Vᵀ*B*T)ᵀ)⁻¹.trace at low
  rw [←eq,transpose_transpose,div_inv_eq_mul] at low
  have top := rectangular_estimator_floor X Z lp (η:=1) zero_lt_one
  dsimp only at top
  rw [inv_one,one_smul,one_smul,zx,zz] at top
  exact low.trans top

#print axioms correlated_direct_estimator_positive
end VolumePaper.MultiEnd
