import VolumePaper.MultiEndDirectSmallNoise
import VolumePaper.MultiEndBridgeSmallNoise
import VolumePaper.MultiEndDirectRotateCompletion

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- One real orthogonal basis for all actual bridge and conditional-noise
tests. The two lower scores use the same physical head frame. -/
theorem direct_joint_frame {ι κ : Type} [Fintype ι] [Fintype κ] {N r b q₀ L : ℕ} (np : 0<N)
    (α : (Fin r⊕Fin b)≃Fin N) (e : Fin r ↪ Fin N)
    (q : ι→ℕ) (f : ∀j,Fin (q j) ↪ Fin N) (O : ∀j,RealOrthogonal (q j)) (w : ∀j,Fin (q j)→ℝ)
    (qb : κ→ℕ) (fb : ∀j,Fin (qb j) ↪ Fin N) (wb : Fin b→ℝ) (lp : 0<L)
    (fit : L≤q₀) (bf : L≤b) (room : ∀j,q₀≤q j) (broom : ∀j,q₀≤qb j)
    {u c δ H τ : ℝ} (up : 0<u) (cp : 0<c) (dp : 0<δ) (ds : δ<1) (hn : 1≤H) (tp : 0<τ)
    (wn : ∀j i,0≤w j i) (wc : ∀j i,w j i≤c) (bn : ∀i,0≤wb i) (bc : ∀i,wb i≤c)
    (rank : (L:ℝ)*u⁻¹≤(δ/2)*(H-1))
    (ratio : ENNReal.ofReal (δ/4)*haarFrame N r e (someHaarMinor (q:=q₀) u H)+
      (Fintype.card ι:ℝ≥0∞)*((N.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ))))
      <ENNReal.ofReal (δ/4))
    (bridgeBudget : (Fintype.card κ:ℝ≥0∞)*((N.choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ))))<ENNReal.ofReal (δ/4)) :
    ∃P : Square N,Orthogonal P ∧
      let U := P.submatrix id (fun i=>α (.inl i))
      let W := P.submatrix id (fun i=>α (.inr i))
      (∀j,((1-δ)*((∑i,w j i)-τ)/(q j:ℝ))*H ≤
        weightedGram (w j) (directRowResolvent N u ((U.submatrix (f j) id)ᵀ*(O j).val))) ∧
      ∀j,let R := U.submatrix (fb j) id
         let C := W.submatrix (fb j) id
         let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (qb j)))⁻¹
         ((1-δ)*((∑i,wb i)-τ)/b)*(H-1)≤weightedGram wb (Cᵀ*A*C) := by
  let idx : Fin r ↪ Fin N := ⟨fun i=>α (.inl i),fun _ _ h=>Sum.inl_injective (α.injective h)⟩
  have rk := rank.trans (mul_le_mul_of_nonneg_left (sub_le_self H zero_le_one) (by positivity))
  obtain ⟨U,pu,raw,score⟩ := direct_small_noise_menu np e q f O w lp (fun j=>fit.trans (room j))
    room up cp dp ds (zero_le_one.trans hn) tp wn wc rk ratio
  obtain ⟨S,ort,head⟩ := extend_parseval idx U pu
  let W := S.submatrix id (fun i=>α (.inr i))
  obtain ⟨Z,protect⟩ := direct_small_bridge np lp bf α S ort U W head (fun _ _=>rfl)
    qb fb broom wb up cp dp ds tp hn bn bc raw rank bridgeBudget
  obtain ⟨P,po,same,axes⟩ := rotated_bridge_completion α S ort Z
  have heads : P.submatrix id (fun i=>α (.inl i))=U := by ext i j; exact (same i j).trans (head i j)
  have bridge : P.submatrix id (fun i=>α (.inr i))=W*Z.val := by ext i j; exact axes i j
  refine ⟨P,po,?_⟩
  dsimp only
  rw [heads,bridge]
  refine ⟨score,fun j=>?_⟩
  have eq : (W*Z.val).submatrix (fb j) id=(W.submatrix (fb j) id)*Z.val := rfl
  rw [eq,transpose_mul]
  simpa only [Matrix.mul_assoc] using protect j

#print axioms direct_joint_frame
end VolumePaper.MultiEnd
