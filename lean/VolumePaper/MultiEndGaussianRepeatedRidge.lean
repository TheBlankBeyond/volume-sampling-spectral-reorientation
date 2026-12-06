import VolumePaper.MultiEndGaussianRidgeWitness
import VolumePaper.MultiEndRidgeRepresentatives
import VolumePaper.MultiEndKernelRidgeWhitening

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- The first Gaussian frame handles arbitrary repetitions of its rows.
Its conditional ridge bound already absorbs both duplicate directions
and determinant-weighted deletions. -/
theorem gaussian_repeated_row_ridge {t h : ℕ} (ht : 4≤t) (hp : 0<h) (size : 3*Real.sqrt t≤h) :
    ∃U : RMat (4*t) t,Parseval U ∧
      ∀{ι : Type} [Fintype ι] [DecidableEq ι],Fintype.card ι≤t → ∀f : ι → Fin (4*t),
        ∀w D B : ℝ,0<w → 0<D →
        (D • (1 : Matrix ι ι ℝ)+w • ((U.submatrix f id)*(U.submatrix f id)ᵀ))⁻¹.trace≤B →
        (((t:ℝ)/128)/w)*((Fintype.card ι:ℝ)-h-2*B*D) ≤
          (7/2:ℝ)*B*((t:ℝ)-Fintype.card ι+h+2*B*D) := by
  classical
  obtain ⟨x,white,ridge⟩ := gaussian_physical_ridge_witness ht hp size
  let W := (rawColumns x)ᵀ
  let c := (t:ℝ)/128
  have cp : 0<c := by
    have a : (4:ℝ)≤t := by exact_mod_cast ht
    dsimp only [c]; linarith
  have strong : (Wᵀ*W-c • (1 : Square t)).PosDef := by
    have hh := (Matrix.PosDef.one.smul cp).add_posSemidef white
    convert hh using 1
    dsimp [W,c]
    rw [transpose_transpose,show (t:ℝ)/64=t/128+t/128 by ring,add_smul]
    abel
  obtain ⟨T,ut,par,_⟩ := whitening W cp strong
  have gT := gram_of_whitening W T ut par
  rw [gT] at strong
  refine ⟨W*T,par,?_⟩
  intro ι _ _ st f w D B wp dp budget
  obtain ⟨s,small,dups,g,short⟩ := representative_ridge_budget f (W*T) dp wp budget
  let M := W.submatrix g id
  change (D • (1 : Square s)+w • ((M*T)*(M*T)ᵀ))⁻¹.trace≤B at short
  have compare := restricted_ridge_whitening M T ut dp wp cp strong.posSemidef
  have one := rectangular_ridge_trace M dp (div_pos wp cp)
  have two := rectangular_ridge_trace (M*T) dp wp
  have row : (D • (1 : Square s)+(w/c) • (M*Mᵀ))⁻¹.trace≤B := by
    apply le_of_mul_le_mul_left (a:=D) _ dp
    linarith only [mul_le_mul_of_nonneg_left compare dp.le,one,two,mul_le_mul_of_nonneg_left short dp.le]
  have pd : (M*Mᵀ).PosDef := (ridge (small.trans st) g).1
  let q := c/w
  have qp : 0<q := div_pos cp wp
  let A := M*Mᵀ+(q*D) • (1 : Square s)
  have ap : A.PosDef := pd.add_posSemidef (Matrix.PosSemidef.one.smul (mul_nonneg qp.le dp.le))
  have eq : D • (1 : Square s)+(w/c) • (M*Mᵀ)=q⁻¹ • A := by
    dsimp only [A]
    rw [smul_add,smul_smul,←mul_assoc,inv_mul_cancel₀ qp.ne',one_mul,add_comm]
    congr 2
    dsimp [q]; rw [inv_div]
  rw [eq,inv_smul_real _ (inv_ne_zero qp.ne') ap.det_pos.ne',trace_smul,inv_inv,smul_eq_mul] at row
  have amount := (ridge (small.trans st) g).2 q D B qp dp.le row
  have bp : 0≤B := (mul_nonneg qp.le ap.inv.posSemidef.trace_nonneg).trans row
  change q*((Fintype.card ι:ℝ)-h-2*B*D)≤(7/2:ℝ)*B*((t:ℝ)-Fintype.card ι+h+2*B*D)
  apply (mul_le_mul_of_nonneg_left (show (Fintype.card ι:ℝ)-h-2*B*D≤s-h-B*D by linarith only [dups]) qp.le).trans
  apply amount.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) bp)
  linarith only [dups]

#print axioms gaussian_repeated_row_ridge
end VolumePaper.MultiEnd
