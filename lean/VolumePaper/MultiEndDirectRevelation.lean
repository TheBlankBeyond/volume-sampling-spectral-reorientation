import VolumePaper.MultiEndRidgeNullity
import VolumePaper.MultiEndFreeEstimator
import Mathlib.Analysis.Matrix.Spectrum

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- A deterministic basis of the unseen latent space, allowing dependent and zero reveals. -/
theorem direct_revelation_kernel {e b : ℕ} (Y : RMat e b) :
    ∃v : ℕ, v≤b ∧ b≤v+e ∧ ∃V : RMat b v,Parseval V ∧ Y*V=0 := by
  classical
  let G := Yᵀ*Y
  have ps : G.PosSemidef := posSemidef_conjTranspose_mul_self Y
  let Q : Square b := ps.1.eigenvectorUnitary
  let u := ps.1.eigenvalues
  have ort : Qᵀ*Q=1 := Unitary.coe_star_mul_self ps.1.eigenvectorUnitary
  have rep : G=Q*diagonal u*Qᵀ := ps.1.spectral_theorem
  let Z := univ.filter (fun i => u i=0)
  let tag : Fin Z.card ↪ Fin b := Z.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have zero (i : Fin Z.card) : u (tag i)=0 := (mem_filter.mp (Z.equivFin.symm i).property).2
  let S := (1 : Square b).submatrix id tag
  let V := Q*S
  have ss : Sᵀ*S=1 := by
    ext i j
    change (∑a,(1 : Square b) a (tag i)*(1 : Square b) a (tag j))=_
    simp [Matrix.one_apply,tag.injective.eq_iff,eq_comm]
  have vv : Parseval V := by
    change (Q*S)ᵀ*(Q*S)=1
    rw [transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Sᵀ,ort,Matrix.mul_one,ss]
  have ds : diagonal u*S=0 := by
    ext i j
    rw [Matrix.diagonal_mul]
    change u i*(1 : Square b) i (tag j)=0
    by_cases h : i=tag j
    · simp [h,zero]
    · simp [Matrix.one_apply,h]
  have gv : G*V=0 := by
    rw [rep,show V=Q*S from rfl]
    rw [Matrix.mul_assoc _ Qᵀ,←Matrix.mul_assoc Qᵀ,ort,Matrix.one_mul,Matrix.mul_assoc,ds,Matrix.mul_zero]
  have kill : Y*V=0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    change (Y*V)ᵀ*(Y*V)=0
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Yᵀ,show Yᵀ*Y*V=0 from gv,Matrix.mul_zero]
  have count : G.rank=Zᶜ.card := by
    rw [ps.1.rank_eq_card_non_zero_eigs]
    simp [Z,u,Fintype.card_subtype]
  have bound : G.rank≤e := (rank_mul_le_right Yᵀ Y).trans ((rank_le_card_height Y).trans_eq (Fintype.card_fin e))
  have vb : Z.card≤b := by simpa using Z.card_le_univ
  rw [count,card_compl,Fintype.card_fin] at bound
  exact ⟨Z.card,vb,by omega,V,vv,kill⟩

/-- Removing all the information in e revealed rows costs at most e times
the latent variance cap on the total singleton trace. -/
theorem direct_revelation_trace {q b v : ℕ} (X : RMat q b) (V : RMat b v) (pv : Parseval V)
    {K : ℝ} (cap : (K • (1 : Square b)-Xᵀ*X).PosSemidef) :
    let D := (X*V)*(X*V)ᵀ
    D.PosSemidef ∧ (X*Xᵀ-D).PosSemidef ∧ (X*Xᵀ).trace-D.trace≤K*((b:ℝ)-v) := by
  let P := (1 : Square b)-V*Vᵀ
  have tr : Pᵀ=P := by simp [P]
  have idp : P*P=P := by
    dsimp only [P]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    rw [Matrix.mul_assoc V Vᵀ,←Matrix.mul_assoc Vᵀ V,show Vᵀ*V=1 from pv,Matrix.one_mul]
    abel
  have pos : P.PosSemidef := by
    have a : (P*Pᵀ).PosSemidef := posSemidef_self_mul_conjTranspose P
    rwa [tr,idp] at a
  have eq : X*Xᵀ-(X*V)*(X*V)ᵀ=X*P*Xᵀ := by
    simp [P,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  have pTrace : P.trace=(b:ℝ)-v := by
    rw [show P=1-V*Vᵀ from rfl,trace_sub,trace_mul_comm,show Vᵀ*V=1 from pv,trace_one,trace_one]
    simp
  have gap := (cap.mul_mul_conjTranspose_same P).trace_nonneg
  change 0≤(P*(K • (1 : Square b)-Xᵀ*X)*Pᵀ).trace at gap
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,tr,idp,
    trace_sub,trace_smul,smul_eq_mul,pTrace] at gap
  have order : (P*(Xᵀ*X)*P).trace=(X*P*Xᵀ).trace := by
    rw [trace_mul_comm (P*(Xᵀ*X)) P,←Matrix.mul_assoc,idp,←Matrix.mul_assoc,
      trace_mul_comm _ X]
    rw [Matrix.mul_assoc]
  refine ⟨posSemidef_self_mul_conjTranspose _,?_,?_⟩
  · rw [eq];exact pos.mul_mul_conjTranspose_same X
  · change (X*Xᵀ).trace-((X*V)*(X*V)ᵀ).trace≤_
    rw [←trace_sub,eq,←order];exact sub_nonneg.mp gap

end VolumePaper.MultiEnd


