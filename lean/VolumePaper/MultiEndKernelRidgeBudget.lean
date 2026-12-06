import VolumePaper.MultiEndKernelRidgeWhitening
import VolumePaper.MultiEndRidgeBudget

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- The actual change of coordinates inside the transported kernel also
preserves the full regularized information comparison. -/
theorem kernel_whitening_factor {n t v : ℕ} (W : RMat n t) (T : Square t) (ut : IsUnit T)
    (par : Parseval (W*T)) {c : ℝ} (cp : 0<c) (strong : (Wᵀ*W-c • (1 : Square t)).PosDef)
    (V : RMat t v) (pv : Parseval V) :
    ∃S : Square v,IsUnit S ∧ Parseval ((T⁻¹*V)*S) ∧ (S⁻¹ᵀ*S⁻¹-c • 1).PosDef := by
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
  have eq := gram_of_whitening Z S us ps
  rw [eq] at zstrong
  exact ⟨S,us,ps,zstrong⟩

/-- Supporting-line ridge inequality for the whitened tall tested block,
given its actual raw coordinate principal-minor trace estimates. -/
theorem nested_ridge_budget {u v h : ℕ} (fit : v≤u) (hp : 0<h) (M : RMat u v)
    (pd : (Mᵀ*M).PosDef) (S : Square v) (su : IsUnit S) {c : ℝ} (cp : 0<c)
    (strong : (S⁻¹ᵀ*S⁻¹-c • (1 : Square v)).PosSemidef)
    (minor : ∀J : Finset (Fin v),(J.card-h:ℕ)/((7/2:ℝ)*(u-J.card+h:ℕ))≤(principal (Mᵀ*M) J)⁻¹.trace)
    {L η B : ℝ} (lp : 0<L) (np : 0<η)
    (pay : (L⁻¹ • (1 : Square v)+η⁻¹ • ((M*S)ᵀ*(M*S)))⁻¹.trace≤B) :
    (c*η)*((v:ℝ)-h-B*L⁻¹)≤(7/2:ℝ)*B*((u:ℝ)-v+h+B*L⁻¹) := by
  let q := c*η
  have qp : 0<q := mul_pos cp np
  have raw := (restricted_ridge_whitening M S su (inv_pos.mpr lp) (inv_pos.mpr np) cp strong).trans pay
  let A := Mᵀ*M
  let P := A+(q*L⁻¹) • (1 : Square v)
  have pp : P.PosDef := pd.add_posSemidef (Matrix.PosSemidef.one.smul (mul_nonneg qp.le (inv_nonneg.mpr lp.le)))
  have eq : L⁻¹ • (1 : Square v)+(η⁻¹/c) • A=q⁻¹ • P := by
    dsimp only [P]
    rw [smul_add,smul_smul,←mul_assoc,inv_mul_cancel₀ qp.ne',one_mul,add_comm]
    congr 2
    dsimp only [q]
    rw [_root_.mul_inv_rev,div_eq_mul_inv]
  change (L⁻¹ • (1 : Square v)+(η⁻¹/c) • A)⁻¹.trace≤B at raw
  rw [eq,inv_smul_real _ (inv_ne_zero qp.ne') pp.det_pos.ne',trace_smul,inv_inv,smul_eq_mul] at raw
  apply ridge_budget_from_minor_floors fit A pd (7/2) h q L⁻¹ B (by norm_num) (by exact_mod_cast hp)
    qp (inv_nonneg.mpr lp.le) _ raw
  intro J
  have cj : J.card≤u := (J.card_le_univ.trans_eq (Fintype.card_fin v)).trans fit
  have bound := minor J
  rw [Nat.cast_add,Nat.cast_sub cj] at bound
  apply le_trans _ bound
  have num : (J.card:ℝ)-h≤(J.card-h:ℕ) := by
    by_cases hh : h≤J.card
    · rw [Nat.cast_sub hh]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      push_cast
      exact sub_nonpos.mpr (by exact_mod_cast (by omega : J.card≤h))
  exact div_le_div_of_nonneg_right num (mul_nonneg (by norm_num)
    (add_nonneg (sub_nonneg.mpr (by exact_mod_cast cj)) (Nat.cast_nonneg h)))

#print axioms nested_ridge_budget
end VolumePaper.MultiEnd
