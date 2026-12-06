import VolumePaper.MultiEndAnisotropicGameBudget
import VolumePaper.MultiEndPhysicalAnisotropicRidge
import VolumePaper.MultiEndRidgeRepresentatives
import VolumePaper.MultiEndPopulation

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- The grouped construction on all original rows, including paid redundant
observations, preserves the individual strong eigenweights. D₀ prices the
duplicates and D prices the rectangular correction; these can differ. -/
theorem grouped_omission_trace_budget {N r t k : ℕ} (npos : 0<N) (fit : k≤r+t)
    (v : Fin (r+t)→ℝ) (vp : ∀j,0<v j) (U : RMat N r) (pu : Parseval U)
    (q : Fin N→ℕ) (qp : ∀i,0<q i) (e : (Σi,Fin (q i))≃Fin (r+t))
    (w : Fin r→ℝ) (wp : ∀i,0<w i) {a c D₀ D u : ℝ} (ap : 0<a) (cn : 0≤c)
    (dp : 0<D₀) (more : D₀≤D) (up : 0<u)
    (strong : ∀i,w i≤v (i.castAdd t)) (weak : ∀i : Fin t,(v (i.natAdd r))⁻¹≤c)
    (pop : ∀i,a≤(N:ℝ)*q i) (noise : ∀i,c*((N:ℝ)*q i)≤D₀) (cap : ∀i,D*w i≤u) :
    let B := x v k/a
    ∃s : ℕ,s≤r+t-k ∧ ((r+t-k:ℕ):ℝ)-s≤D₀*B ∧ ∃f : Fin s ↪ Fin N,
      let X := sqrt (N:ℝ) • (U.submatrix f id)
      (∑i,w i*(Xᵀ*X+u • (1 : Square r))⁻¹ i i)+((s:ℝ)-r)/D≤B := by
  classical
  let b (i : Fin r) := (sqrt (w i))⁻¹
  let T := diagonal b
  let tag (i : Fin (r+t)) := (e.symm i).1
  let V : RMat (r+t) r := fun i j=>U (tag i) j/sqrt (q (tag i))
  let W := (sqrt (N:ℝ) • U)*T
  let B := x v k/a
  have pv : Parseval V := population_lift q qp e U pu
  have lim (i : Fin r) : (v (i.castAdd t))⁻¹≤(b i)^2 := by
    simpa [b,inv_pow,sq_sqrt (wp i).le] using inv_anti₀ (wp i) (strong i)
  obtain ⟨J,sz,budget⟩ := anisotropic_omission_game_budget fit v vp V pv b cn lim weak
  let f (j : J) := tag j.val
  let z (j : J) := sqrt (N:ℝ)*sqrt (q (f j))
  have np : 0<(N:ℝ) := by exact_mod_cast npos
  have pk (j : J) : 0<(q (f j):ℝ) := by exact_mod_cast qp (f j)
  have zp (j : J) : 0<z j := mul_pos (sqrt_pos.mpr np) (sqrt_pos.mpr (pk j))
  have zsq (j : J) : (z j)^2=(N:ℝ)*q (f j) := by simp [z,mul_pow,sq_sqrt np.le,sq_sqrt (pk j).le]
  have full := budget z a D₀ ap.le dp zp (fun j=>by rw [zsq]; exact pop (f j))
    (fun j=>by rw [zsq]; exact noise (f j))
  have eq : diagonal z*rows (V*T) J=W.submatrix f id := by
    ext i j
    simp only [diagonal_mul,rows,Matrix.submatrix_apply,Matrix.mul_diagonal,T,W,Matrix.smul_apply,smul_eq_mul,id_eq]
    change z i*(U (f i) j/sqrt (q (f i))*b j)=sqrt (N:ℝ)*U (f i) j*b j
    dsimp only [z]; field_simp [(sqrt_pos.mpr (pk i)).ne']
  dsimp only at full
  rw [eq] at full
  have rb : (D₀ • (1 : Matrix J J ℝ)+(W.submatrix f id)*(W.submatrix f id)ᵀ)⁻¹.trace≤B :=
    (le_div_iff₀ ap).mpr (by simpa only [mul_comm] using full)
  obtain ⟨s,sc,loss,g,short⟩ := representative_ridge_budget f W (w:=1) dp zero_lt_one (by simpa using rb)
  rw [Fintype.card_coe,sz] at sc loss
  refine ⟨s,sc,loss,g,?_⟩
  let Z := W.submatrix g id
  let X := sqrt (N:ℝ) • U.submatrix g id
  have dpos := dp.trans_le more
  have pos (p : ℝ) (pp : 0<p) : (p • (1 : Square s)+Z*Zᵀ).PosDef :=
    (Matrix.PosDef.one.smul pp).add_posSemidef (posSemidef_self_mul_conjTranspose Z)
  have gap : ((D • (1 : Square s)+Z*Zᵀ)-(D₀ • 1+Z*Zᵀ)).PosSemidef := by
    rw [add_sub_add_right_eq_sub,←sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr more)
  have inc := (inverse_difference_psd (pos D₀ dp) (pos D dpos) gap).trace_nonneg
  rw [trace_sub] at inc
  have eq₂ : X*T=Z := by ext i j; simp [X,T,Z,W,Matrix.mul_diagonal,Matrix.submatrix_apply,mul_assoc]
  have cost := physical_anisotropic_ridge X w wp dpos up cap
  change _≤(D • (1 : Square s)+(X*T)*(X*T)ᵀ)⁻¹.trace at cost
  rw [eq₂] at cost
  exact cost.trans ((sub_nonneg.mp inc).trans (by simpa [Z] using short))

#print axioms grouped_omission_trace_budget
end VolumePaper.MultiEnd
