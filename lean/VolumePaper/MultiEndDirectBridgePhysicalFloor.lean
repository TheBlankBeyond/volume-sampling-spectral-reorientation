import VolumePaper.MultiEndDirectGroupFloor
import VolumePaper.MultiEndDirectWeightedRows

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

def directSetMap {N : ℕ} (G : Finset (Fin N)) : Fin G.card ↪ Fin N :=
  G.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

def directGroupRaw {α : Type*} {N b : ℕ} (src : α→Fin N) (l : α→ℝ) (B : RMat N b) : Matrix α (Fin b) ℝ :=
  fun x j=>l x*B (src x) j

theorem direct_bridge_physical_floor {α : Type*} [Fintype α] {A : Finset α} {N r b : ℕ}
    {src : α→Fin N} (P : DirectRows A src) (l : α→ℝ) (outside : ∀x,x∉A → l x=0)
    (np : 0<N) (axes : (Fin r⊕Fin b)≃Fin N) (M : Square N) (mo : Orthogonal M)
    (w : Fin b→ℝ) (wn : ∀i,0≤w i) {K L u : ℝ} (kp : 0≤K) (ub : ∀i,w i≤K)
    (lp : 0<L) (up : 0<u) (cap : L⁻¹*K≤(u/N)/2) (C : Matrix (Fin r) α ℝ) :
    let U := M.submatrix id (fun j=>axes (.inl j))
    let V := M.submatrix id (fun j=>axes (.inr j))
    let G := directSetMap P.groups
    let R := U.submatrix G id
    let B := V.submatrix G id
    let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square P.groups.card))⁻¹
    (N:ℝ)*weightedGram w (Bᵀ*A*B)+((r:ℝ)-P.groups.card)*L ≤
      L*directHS (1-C*directGroupRaw src l U)+directHS (C*directGroupRaw src l (V*diagonal (fun j=>sqrt (w j)))) := by
  let G := directSetMap P.groups
  let U := M.submatrix id (fun j=>axes (.inl j))
  let V := M.submatrix id (fun j=>axes (.inr j))
  let B := V.submatrix G id
  let R := U.submatrix G id
  let D := diagonal (fun i=>sqrt (w i))
  let X := B*D
  have ps : (X*Xᵀ).PosSemidef := posSemidef_self_mul_conjTranspose X
  have cc : (K • (1 : Square P.groups.card)-X*Xᵀ).PosSemidef :=
    (direct_complement_weights axes M mo G w wn kp ub).1
  let O : RealOrthogonal P.groups.card := ps.isHermitian.eigenvectorUnitary
  let t := ps.isHermitian.eigenvalues
  have dd : D*Dᵀ=diagonal w := by
    rw [show Dᵀ=D from diagonal_transpose _,diagonal_mul_diagonal]
    exact congrArg diagonal (funext (fun i=>mul_self_sqrt (wn i)))
  have rep : O.val*diagonal t*O.valᵀ=B*diagonal w*Bᵀ := by
    rw [←(show X*Xᵀ=O.val*diagonal t*O.valᵀ from ps.isHermitian.spectral_theorem),←dd]
    simp only [X,transpose_mul,Matrix.mul_assoc]
  let gate := directGate P.groupCode l
  have h := direct_bridge_pairing_floor np R B (1 : RealOrthogonal b) w wn O t ps.eigenvalues_nonneg
    (by simpa only [OneMemClass.coe_one,Matrix.mul_one] using rep) lp up
    (fun i=>(mul_le_mul_of_nonneg_left (eigenvalues_le_of_scalar_cap _ ps _ cc i) (inv_pos.mpr lp).le).trans cap) (C*gate)
  dsimp only at h ⊢
  simp only [OneMemClass.coe_one,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] at h
  have he : directGroupRaw src l U=gate*R := P.group_factor l outside U
  have ne : directGroupRaw src l (V*D)=gate*(B*D) := P.group_factor l outside (V*D)
  rw [he,ne,←Matrix.mul_assoc,←Matrix.mul_assoc]
  exact h

end
end VolumePaper.MultiEnd
