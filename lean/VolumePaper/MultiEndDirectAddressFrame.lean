import VolumePaper.MultiEndDirectJointFrame
import VolumePaper.MultiEndDirectConfiguredBudget
import VolumePaper.MultiEndDirectAddress

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators ENNReal

/-- The jointly protected physical head and bridge basis on every actual
address. The packet may use a singular noise covariance and an arbitrary
eigendecomposition chosen before drawing this basis. -/
theorem direct_address_frame {h N r b q₀ z k₀ : ℕ} (np : 0<N)
    (α : (Fin r⊕Fin b)≃Fin N) (counts : 4*h≤2^k₀) (kp : 0<k₀)
    (F : Fin N→Fin h→Fin z→ℝ) (a : Fin N→Fin h→ℝ) {K A c δ u H τ : ℝ}
    (P : ∀p : DirectRoom h N q₀,DirectPacket p.val F a K A)
    (wb : Fin b→ℝ) (wn : ∀i,0≤wb i) (wc : ∀i,wb i≤c) (limit : K+A≤c)
    (up : 0<u) (cp : 0<c) (dp : 0<δ) (ds : δ<1) (tp : 0<τ)
    (ready : DirectMenuReady N r q₀ k₀ u c H δ τ) :
    ∃O : Square N,Orthogonal O ∧
      let U := O.submatrix id (fun i=>α (.inl i))
      let W := O.submatrix id (fun i=>α (.inr i))
      (∀p : DirectRoom h N q₀,((1-δ)*((∑i,(P p).w i)-τ)/(p.val.J.card:ℝ))*H≤
        weightedGram (P p).w (directRowResolvent N u ((U.submatrix p.val.rowMap id)ᵀ*(P p).O.val))) ∧
      ∀p : DirectBridgeRoom N q₀,let R := U.submatrix (directLabel p.val) id
         let C := W.submatrix (directLabel p.val) id
         let V := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square p.val.card))⁻¹
         ((1-δ)*((∑i,wb i)-τ)/b)*(H-1)≤weightedGram wb (Cᵀ*V*C) := by
  classical
  obtain ⟨e,L,lp,minq,bf,hn,rank,prob,paired⟩ := ready
  have card := direct_address_count h N q₀
  let g (p : DirectBridgeRoom N q₀) : Fin p.val.card ↪ Fin N :=
    p.val.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have p1 : Fintype.card (DirectRoom h N q₀)≤2^(k₀*N) := by
    rw [pow_mul]; exact card.1.trans (Nat.pow_le_pow_left counts _)
  have p2 : Fintype.card (DirectBridgeRoom N q₀)≤2^(k₀*N) := by
    apply card.2.trans
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_right N kp] : N≤k₀*N)
  have real1 : (Fintype.card (DirectRoom h N q₀):ℝ≥0∞)≤(2:ℝ≥0∞)^(k₀*N) := by exact_mod_cast p1
  have real2 : (Fintype.card (DirectBridgeRoom N q₀):ℝ≥0∞)≤(2:ℝ≥0∞)^(k₀*N) := by exact_mod_cast p2
  have dims := Fintype.card_congr α
  simp only [Fintype.card_sum,Fintype.card_fin] at dims
  exact direct_joint_frame np α e (fun p : DirectRoom h N q₀=>p.val.J.card) (fun p=>p.val.rowMap)
    (fun p=>(P p).O) (fun p=>(P p).w) (fun p : DirectBridgeRoom N q₀=>p.val.card) g wb lp minq (by omega)
    (fun p=>p.property) (fun p=>p.property) up cp dp ds hn tp (fun p=>(P p).wn)
    (fun p i=>((P p).cap i).trans limit) wn wc rank
    ((add_le_add le_rfl (mul_le_mul_right' real1 _)).trans_lt prob) ((mul_le_mul_right' real2 _).trans_lt paired)

#print axioms direct_address_frame
end VolumePaper.MultiEnd
