import VolumePaper.MultiEndDirectPatternFloor
import VolumePaper.MultiEndDirectBridgeTrace

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model VolumePaper.Design
open scoped BigOperators
noncomputable section

def DirectRows.groups {α : Type*} [Fintype α] {A : Finset α} {src : α→Fin N}
    (P : DirectRows A src) := P.E∪P.J

def DirectRows.groupCode {α : Type*} [Fintype α] {A : Finset α} {src : α→Fin N}
    (P : DirectRows A src) (x : α) : Option (Fin P.groups.card) :=
  if hi:src x∈P.groups then some (P.groups.equivFin ⟨src x,hi⟩) else none

theorem DirectRows.group_factor {α β : Type*} [Fintype α] {A : Finset α} {src : α→Fin N}
    (P : DirectRows A src) (l : α→ℝ) (outside : ∀x,x∉A → l x=0) (V : Matrix (Fin N) β ℝ) :
    (fun x k=>l x*V (src x) k : Matrix α β ℝ)=
      directGate P.groupCode l*V.submatrix (directLabel P.groups) id := by
  ext x k;rw [direct_gate_eval]
  by_cases hi:src x∈P.groups
  · simp [DirectRows.groupCode,hi,directLabel]
  · have no : x∉A := by intro hx;apply hi;change src x∈P.E∪P.J;rw [P.covers];exact mem_image_of_mem src hx
    simp [DirectRows.groupCode,hi,outside x no]

theorem direct_group_dimension_price {α : Type*} [Fintype α] {A : Finset α} {src : α→Fin N}
    (P : DirectRows A src) (l : α→ℝ) (outside : ∀x,x∉A → l x=0) (U : RMat N r)
    (C : Matrix (Fin r) α ℝ) :
    (r:ℝ)-P.E.card-P.J.card≤directHS (1-C*(show Matrix α (Fin r) ℝ from fun x j=>l x*U (src x) j)) := by
  have eq := card_union_of_disjoint P.dis
  have h := direct_hidden_head_price (U.submatrix (directLabel P.groups) id) (C*directGate P.groupCode l)
  rw [P.group_factor l outside U,←Matrix.mul_assoc]
  have sc : (P.groups.card:ℝ)=(P.E.card:ℝ)+P.J.card := by exact_mod_cast eq
  rw [show (r:ℝ)-P.E.card-P.J.card=(r:ℝ)-P.groups.card by linarith only [sc]]
  exact h

theorem direct_bridge_pairing_floor {r g b N : ℕ} (np : 0<N) (R : RMat g r)
    (B : RMat g b) (Z : RealOrthogonal b) (w : Fin b→ℝ) (wn : ∀i,0≤w i)
    (O : RealOrthogonal g) (t : Fin g→ℝ) (tn : ∀i,0≤t i)
    (spec : O.val*diagonal t*O.valᵀ=(B*Z.val)*diagonal w*(B*Z.val)ᵀ)
    {L u : ℝ} (lp : 0<L) (up : 0<u) (cap : ∀i,L⁻¹*t i≤(u/N)/2)
    (C : RMat r g) :
    let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square g))⁻¹
    (N:ℝ)*weightedGram w (Z.valᵀ*(Bᵀ*A*B)*Z.val)+((r:ℝ)-g)*L ≤
      L*directHS (1-C*R)+directHS (C*((B*Z.val)*diagonal (fun i=>sqrt (w i)))) := by
  have pv : Parseval (1 : Square r) := by simp [Parseval]
  have h := correlated_direct_estimator R (1 : Square r) pv O.val O.property.1 C t tn lp
    (div_pos up (by exact_mod_cast np)) cap
  dsimp only at h ⊢
  rw [direct_bridge_estimator_pairing np R B Z w O t spec up,Matrix.mul_one,spec,trace_add,
    trace_smul,smul_eq_mul] at h
  have dd : diagonal (fun i=>sqrt (w i))*diagonal (fun i=>sqrt (w i))=diagonal w := by
    rw [diagonal_mul_diagonal];exact congrArg diagonal (funext (fun i=>mul_self_sqrt (wn i)))
  convert h using 1
  simp only [directHS,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (diagonal _) (diagonal _),dd]

end
end VolumePaper.MultiEnd


