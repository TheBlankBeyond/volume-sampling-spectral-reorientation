import VolumePaper.MultiEndDirectSelectionRows
import VolumePaper.MultiEndDirectPatternCovariance
import VolumePaper.MultiEndDirectCorrelatedReveal
import VolumePaper.MultiEndDirectPhysicalPairing

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

noncomputable section

def directRaw {α β : Type*} {N h : ℕ} (src : α→Fin N) (tag : α→Fin h)
    (l : α→ℝ) (F : Fin N→Fin h→β→ℝ) : Matrix α β ℝ :=
  fun x k=>l x*F (src x) (tag x) k

def DirectRows.singleRows {α β : Type*} [Fintype α] {A : Finset α} {src : α→Fin N}
    (P : DirectRows A src) (tag : α→Fin h) (F : Fin N→Fin h→β→ℝ) : Matrix (Fin P.J.card) β ℝ :=
  fun i k=>F (directLabel P.J i) (tag (P.obs i)) k

/-- The local and contrast source estimator at every actual observation
dominates the regularized row pairing at the deterministic singleton pattern. -/
theorem direct_physical_pattern_floor {α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset α} {N h r b y t : ℕ} {src : α→Fin N} (P : DirectRows A src)
    (tag : α→Fin h) (l : α→ℝ) (outside : ∀x,x∉A → l x=0)
    (U : RMat N r) (F : Fin N→Fin h→Fin b→ℝ)
    (Y : Matrix α (Fin y) ℝ) (a : Fin P.J.card→ℝ) (ap : ∀i,0≤a i)
    (dy : ∀i,(Y*Yᵀ) (P.obs i) (P.obs i)=(l (P.obs i))^2*a i)
    (oy : ∀i x,x≠P.obs i → (Y*Yᵀ) (P.obs i) x=0)
    (W : RMat b t) (pw : Parseval W) (kill : P.freeRows F*W=0)
    (O : Square P.J.card) (ort : Orthogonal O) (w : Fin P.J.card→ℝ) (wn : ∀i,0≤w i)
    (spec : (P.singleRows tag F*W)*(P.singleRows tag F*W)ᵀ+diagonal a=O*diagonal w*Oᵀ)
    {L u : ℝ} (lp : 0<L) (up : 0<u) (np : 0<N) (cap : ∀i,L⁻¹*w i≤(u/N)/2)
    (C : Matrix (Fin r) α ℝ) :
    let G := (U.submatrix (directLabel P.J) id)ᵀ*O
    (N:ℝ)*weightedGram w (directRowResolvent N u G)+((r:ℝ)-P.E.card-P.J.card)*L ≤
      L*directHS (1-C*directRaw src tag l (fun i _ j=>U i j))+
      directHS (C*directRaw src tag l F)+directHS (C*Y) := by
  classical
  let S := directSingleGate P.obs (fun i=>l (P.obs i))
  let T := directGate (P.code tag) l
  let R := U.submatrix (directLabel P.J) id
  let E := P.freeRows (fun g (_:Fin h) k=>U g k)
  let Z := P.singleRows tag F
  let X := P.freeRows F
  have hd : directRaw src tag l (fun i _ j=>U i j)=S*R+T*E :=
    P.factor tag l outside (fun i _ j=>U i j)
  have cd : directRaw src tag l F=S*Z+T*X := P.factor tag l outside F
  obtain ⟨v,_,dim,V,pv,khead⟩ := direct_revelation_kernel (U.submatrix (directLabel P.E) id)
  have cost := direct_correlated_reveal_floor R E Z X V W pv pw (direct_repeated_kernel P U V khead)
    kill (C*S) (C*T) (C*T) a ap O ort w wn spec lp (div_pos up (by exact_mod_cast np)) cap
  dsimp only at cost ⊢
  rw [direct_estimator_pairing_scale np _ _ up,trace_add,trace_add,trace_smul,smul_eq_mul] at cost
  have loc := direct_singleton_local_noise Y P.obs (fun i=>l (P.obs i)) a dy oy C
  have dim' : (r:ℝ)-P.E.card≤v := by exact_mod_cast (show (r:ℤ)-P.E.card≤v by omega)
  have headEq : 1-C*directRaw src tag l (fun i _ j=>U i j)=1-(C*S)*R-(C*T)*E := by
    rw [hd,Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc];abel
  have coreEq : C*directRaw src tag l F=(C*S)*Z+(C*T)*X := by
    rw [cd,Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc]
  rw [headEq,coreEq]
  dsimp only [directHS] at loc ⊢
  change ((C*S)*diagonal a*(C*S)ᵀ).trace≤_ at loc
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right dim' lp.le] :
    _ ≤ (N:ℝ)*weightedGram w (directRowResolvent N u (Rᵀ*O))+((v:ℝ)-P.J.card)*L)
    (cost.trans (by linarith only [loc]))

end
end VolumePaper.MultiEnd
