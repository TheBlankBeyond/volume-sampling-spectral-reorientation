import VolumePaper.GrowingHeadSelectedUpper
import VolumePaper.MultiEndDirectSubtypeCore

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- A rectangular coordinate observation of a prescribed orthogonal
noise factor satisfies its spectral ceiling on both sides. -/
theorem direct_sample_factor_caps {p q : ℕ} (M : Square p) (mo : Orthogonal M)
    (tag : Fin q ↪ Fin p) (t : Fin p→ℝ) (tz : ∀j,0≤t j) {K : ℝ} (kp : 0≤K) (cap : ∀j,t j≤K) :
    let X := M.submatrix tag id*diagonal (fun j=>sqrt (t j))
    (K • (1 : Square q)-X*Xᵀ).PosSemidef ∧ (K • (1 : Square p)-Xᵀ*X).PosSemidef := by
  let F := M.submatrix tag id
  let D := diagonal (fun j=>sqrt (t j))
  let X := F*D
  have back : M*Mᵀ=1 := mul_eq_one_comm.mp mo
  have ff : F*Fᵀ=1 := by
    dsimp only [F];rw [transpose_submatrix]
    change M.submatrix tag (Equiv.refl _)*Mᵀ.submatrix (Equiv.refl _) tag=1
    rw [submatrix_mul_equiv,back]
    ext i j;simp [Matrix.one_apply,tag.injective.eq_iff]
  have dd : D*Dᵀ=diagonal t := by
    rw [show Dᵀ=D from diagonal_transpose _,diagonal_mul_diagonal]
    exact congrArg diagonal (funext (fun i=>Real.mul_self_sqrt (tz i)))
  have diag : (K • (1 : Square p)-diagonal t).PosSemidef := by
    have eq : K • (1 : Square p)-diagonal t = diagonal (fun i => K-t i) := by
      ext i j;by_cases h : i=j <;> simp [h,Matrix.one_apply,diagonal_apply]
    rw [eq];exact posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (cap i))
  have gap : (K • (1 : Square q)-X*Xᵀ).PosSemidef := by
    have h := diag.mul_mul_conjTranspose_same F
    have eq : F*(K • 1-diagonal t)*Fᵀ=K • (1 : Square q)-X*Xᵀ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,ff,←dd]
      simp only [X,transpose_mul,Matrix.mul_assoc]
    exact eq ▸ h
  refine ⟨gap,?_⟩
  have z := VolumePaper.ExpansionSpectralMean.rectangular_gram_cap Xᵀ kp (by simpa using gap)
  change (K • (1 : Square p)-Xᵀ*X).PosSemidef
  simpa only [transpose_transpose] using z

theorem direct_subtype_variance {N d : ℕ} (np : 0<N) (P : Square (d+1)) (Q : Fin d→Square N)
    (w : Fin d→Fin N→ℝ) (diag : ∀j i,(∑t,w j t*(Q j i t)^2)=(∑t,w j t)/N)
    (unit : ∀a,(d+1:ℕ)*(∑j : Fin d,(P a j.succ)^2)=(d:ℝ))
    (a : Fin (d+1)) (i : Fin N) {lo width : ℝ}
    (lb : ∀j,lo≤∑t,w j t) (ub : ∀j,(∑t,w j t)≤lo+width) :
    let V := (d+1:ℕ)*∑j : Fin d,∑t,w j t*(P a j.succ*Q j i t)^2
    (∑j,∑t,w j t)-(d:ℝ)*width≤N*V ∧ N*V≤(∑j,∑t,w j t)+(d:ℝ)*width := by
  let c (j : Fin d) := ∑t,w j t
  let h := ((d+1:ℕ):ℝ)
  let b (j : Fin d) := (P a j.succ)^2
  have np' : (0:ℝ)<N := by exact_mod_cast np
  have hp : 0≤h := by dsimp [h];positivity
  have tot : h*(∑j,b j)=d := unit a
  have eq (j : Fin d) : (∑t,w j t*(P a j.succ*Q j i t)^2)=b j*(c j/N) := by
    rw [show c j/N=∑t,w j t*(Q j i t)^2 from (diag j i).symm,mul_sum]
    exact sum_congr rfl (fun j _=>by dsimp only [b];ring)
  have ceq : (N:ℝ)*(h*∑j : Fin d,b j*(c j/N))=h*∑j,b j*c j := by
    simp_rw [←mul_div_assoc,←sum_div]
    field_simp
  have ave_low := sum_le_sum (s:=univ) (fun j _=>lb j)
  have ave_hi := sum_le_sum (s:=univ) (fun j _=>ub j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ave_low ave_hi
  have bL := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (lb j) (sq_nonneg (P a j.succ)))
  have bH := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (ub j) (sq_nonneg (P a j.succ)))
  change (∑j,b j*lo)≤∑j,b j*c j at bL
  change (∑j,b j*c j)≤∑j,b j*(lo+width) at bH
  rw [←sum_mul] at bL bH
  have low := mul_le_mul_of_nonneg_left bL hp
  have hi := mul_le_mul_of_nonneg_left bH hp
  rw [←mul_assoc,tot] at low hi
  dsimp only
  simp_rw [eq]
  rw [ceq]
  change (∑j,c j)-(d:ℝ)*width≤h*∑j,b j*c j ∧ h*∑j,b j*c j≤(∑j,c j)+(d:ℝ)*width
  change _≤∑j,c j at ave_low
  change (∑j,c j)≤_ at ave_hi
  constructor <;> linarith only [low,hi,ave_low,ave_hi]

end VolumePaper.MultiEnd


