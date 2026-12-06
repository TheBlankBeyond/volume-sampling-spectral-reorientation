import VolumePaper.DesignWhitening
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Finset Matrix VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- Recover the Gram of a frame from any invertible whitening map. -/
theorem gram_of_whitening {n t : ℕ} (W : RMat n t) (T : Square t) (ut : IsUnit T)
    (par : Parseval (W*T)) : Wᵀ*W=T⁻¹ᵀ*T⁻¹ := by
  have unit := (Matrix.isUnit_iff_isUnit_det T).mp ut
  have left : T⁻¹ᵀ*Tᵀ=1 := by rw [←transpose_mul,mul_nonsing_inv _ unit,transpose_one]
  have right := mul_nonsing_inv T unit
  unfold Parseval at par
  rw [transpose_mul] at par
  have eq := congrArg (fun P => T⁻¹ᵀ*P*T⁻¹) par
  simp only [mul_one] at eq
  calc
    Wᵀ*W=(T⁻¹ᵀ*Tᵀ)*Wᵀ*W*(T*T⁻¹) := by rw [left,right,Matrix.one_mul,Matrix.mul_one]
    _ = T⁻¹ᵀ*((Tᵀ*Wᵀ)*(W*T))*T⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := eq

/-- An invertible contraction with inverse squared singular values at
least c multiplies every tall full-column-rank inverse trace by c. -/
theorem tall_gram_congruence {u v : ℕ} (M : RMat u v) (S : Square v) (us : IsUnit S)
    (pd : (Mᵀ*M).PosDef) {c : ℝ} (strong : (S⁻¹ᵀ*S⁻¹-c • (1 : Square v)).PosSemidef) :
    c*(Mᵀ*M)⁻¹.trace≤((M*S)ᵀ*(M*S))⁻¹.trace := by
  let A := Mᵀ*M
  have ha : A.PosDef := pd
  have ua := (Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit
  have sym : A⁻¹ᵀ=A⁻¹ := by exact ha.inv.isHermitian.eq
  let L := M*A⁻¹
  have gram : Lᵀ*L=A⁻¹ := by
    dsimp only [L]
    rw [transpose_mul,sym,Matrix.mul_assoc,←Matrix.mul_assoc Mᵀ M,show Mᵀ*M=A from rfl,
      mul_nonsing_inv _ ua,mul_one]
  have tr := (strong.mul_mul_conjTranspose_same L).trace_nonneg
  change 0≤(L*(S⁻¹ᵀ*S⁻¹-c • 1)*Lᵀ).trace at tr
  rw [trace_mul_cycle,Matrix.mul_assoc,←Matrix.mul_assoc Lᵀ L,gram,Matrix.mul_sub,trace_sub,
    Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul] at tr
  have final : ((M*S)ᵀ*(M*S))⁻¹.trace=(A⁻¹*(S⁻¹ᵀ*S⁻¹)).trace := by
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Mᵀ M,show Mᵀ*M=A from rfl,
      Matrix.mul_inv_rev,Matrix.mul_inv_rev,transpose_nonsing_inv]
    rw [Matrix.mul_assoc,trace_mul_comm S⁻¹ (A⁻¹*Sᵀ⁻¹),Matrix.mul_assoc]
  rw [final]
  exact sub_nonneg.mp tr

/-- Whiten an arbitrary physical frame while transporting every tested
kernel basis. The new basis is isometric, kills the same exceptional
observations, and has the scaled inverse trace on the other rows. -/
theorem whitening_on_kernel {n t : ℕ} (W : RMat n t) {c : ℝ} (cp : 0<c)
    (strong : (Wᵀ*W-c • (1 : Square t)).PosDef) :
    ∃T : Square t,IsUnit T ∧ Parseval (W*T) ∧
      ∀{e u v : ℕ} (E : RMat e t) (D : RMat u t) (V : RMat t v),
        Parseval V → E*V=0 → ((D*V)ᵀ*(D*V)).PosDef →
        ∃P : RMat t v,Parseval P ∧ (E*T)*P=0 ∧ (((D*T)*P)ᵀ*((D*T)*P)).PosDef ∧
          c*((D*V)ᵀ*(D*V))⁻¹.trace≤(((D*T)*P)ᵀ*((D*T)*P))⁻¹.trace := by
  obtain ⟨T,ut,par,_⟩ := whitening W cp strong
  refine ⟨T,ut,par,?_⟩
  intro e u v E D V pv ev pd
  let Z := T⁻¹*V
  have vv : Vᵀ*V=1 := pv
  have inj : Function.Injective V.mulVec := by
    intro x y eq
    have h := congrArg (fun z => Vᵀ*ᵥz) eq
    simpa only [mulVec_mulVec,vv,one_mulVec] using h
  have scomp := strong.conjTranspose_mul_mul_same (B:=V) inj
  have zg : Zᵀ*Z=Vᵀ*(Wᵀ*W)*V := by
    dsimp only [Z]
    rw [transpose_mul,gram_of_whitening W T ut par]
    simp only [Matrix.mul_assoc]
  have zstrong : (Zᵀ*Z-c • 1).PosDef := by
    rw [zg]
    convert scomp using 1
    change _=Vᵀ*(Wᵀ*W-c • 1)*V
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,vv]
  obtain ⟨S,us,ps,_⟩ := whitening Z cp zstrong
  have cancel (B : RMat u t) : (B*T)*(Z*S)=(B*V)*S := by
    dsimp only [Z]
    have right := mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp ut)
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc T T⁻¹,right,Matrix.one_mul]
  have ecan : (E*T)*(Z*S)=0 := by
    dsimp only [Z]
    have right := mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp ut)
    calc
      _ = (E*(T*T⁻¹))*V*S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,Matrix.mul_one,ev,Matrix.zero_mul]
  have ss := gram_of_whitening Z S us ps
  rw [ss] at zstrong
  refine ⟨Z*S,ps,ecan,?_,?_⟩
  · rw [cancel,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (D*V)ᵀ (D*V)]
    rw [←Matrix.mul_assoc]
    exact pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr us)
  · rw [cancel]
    exact tall_gram_congruence _ _ us pd zstrong.posSemidef

#print axioms whitening_on_kernel
end VolumePaper.MultiEnd
