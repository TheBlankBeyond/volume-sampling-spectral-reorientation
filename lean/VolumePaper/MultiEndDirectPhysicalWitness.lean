import VolumePaper.MultiEndDirectAddress
import VolumePaper.MultiEndDirectBridgePhysicalFloor
import VolumePaper.UniversalHarmonic

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

theorem direct_minimizing_observation {n k : ℕ} (kn : k≤n) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (O : Square n) (ort : Orthogonal O) :
    ∃I : Finset (Fin n),I.card=k ∧ residual (orientation v O) I≤x v k := by
  let S := (univ : Finset (Fin n)).powersetCard k
  have ne : S.Nonempty := powersetCard_nonempty.mpr (by simpa using kn)
  obtain ⟨I,mem,low⟩ := exists_min_image S (residual (orientation v O)) ne
  exact ⟨I,(mem_powersetCard.mp mem).2,x_lower_of_orientation kn v vp O ort _
    (fun J h=>low J (mem_powersetCard.mpr ⟨subset_univ _,h⟩))⟩

theorem direct_hs_nonneg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : 0≤directHS A :=
  (posSemidef_self_mul_conjTranspose A).trace_nonneg

/-- Conditional and bridge pairings share the physical estimator, its head
budget, and the actual chosen groups. -/
theorem direct_joint_observed {α : Type*} [Fintype α] [DecidableEq α] {N r b d z y : ℕ}
    (src : α→Fin N) (tag : α→Fin (d+1)) (l : α→ℝ)
    (P : DirectRows univ src) (axes : (Fin r⊕Fin b)≃Fin N) (M : Square N) (mo : Orthogonal M)
    (w : Fin b→ℝ) (wn : ∀i,0≤w i) {K Kc A L u : ℝ} (kp : 0≤K) (ub : ∀i,w i≤K)
    (lp : 0<L) (up : 0<u) (np : 0<N) (bc : L⁻¹*K≤(u/N)/2) (nc : L⁻¹*(Kc+A)≤(u/N)/2)
    (F : Fin N→Fin (d+1)→Fin z→ℝ) (a : Fin N→Fin (d+1)→ℝ) (ap : ∀i j,0≤a i j)
    (D : DirectPacket (P.address tag) F a Kc A) (Y : Matrix α (Fin y) ℝ)
    (diag : ∀i,(Y*Yᵀ) (P.obs i) (P.obs i)=(l (P.obs i))^2*a (src (P.obs i)) (tag (P.obs i)))
    (off : ∀i j,j≠P.obs i → (Y*Yᵀ) (P.obs i) j=0) (C : Matrix (Fin r) α ℝ) {H : ℝ}
    (pay : let U := M.submatrix id (fun j=>axes (.inl j))
           let V := M.submatrix id (fun j=>axes (.inr j))
           2*L*directHS (1-C*directGroupRaw src l U)+
             directHS (C*directGroupRaw src l (V*diagonal (fun i=>sqrt (w i))))+
             directHS (C*directRaw src tag l F)+directHS (C*Y)≤H) :
    let U := M.submatrix id (fun j=>axes (.inl j))
    let V := M.submatrix id (fun j=>axes (.inr j))
    let f := (P.address tag).rowMap
    let R := U.submatrix (directSetMap P.groups) id
    let B := V.submatrix (directSetMap P.groups) id
    let A₀ := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square P.groups.card))⁻¹
    2*L*((r:ℝ)-P.E.card-P.J.card)≤H ∧
    (N:ℝ)*weightedGram w (Bᵀ*A₀*B)+
      (N:ℝ)*weightedGram D.w (directRowResolvent N u ((U.submatrix f id)ᵀ*D.O.val))+
      2*L*((r:ℝ)-P.E.card-P.J.card)≤H := by
  let U := M.submatrix id (fun j=>axes (.inl j))
  let V := M.submatrix id (fun j=>axes (.inr j))
  let p := P.address tag
  let aj (i : Fin P.J.card) := a (directLabel P.J i) (tag (P.obs i))
  have out (x:α) (no:x∉(univ : Finset α)) : l x=0 := (no (mem_univ _)).elim
  have Xeq : P.singleRows tag F=p.singleRows F := by
    ext i k;change F _ _ _=F _ (p.tag (directLabel P.J i)) _;rw [P.address_tag]
    rfl
  have aeq : aj=p.single a := by
    funext i;change a _ _=a _ (p.tag (directLabel P.J i));rw [P.address_tag]
    rfl
  have dy (i) : (Y*Yᵀ) (P.obs i) (P.obs i)=(l (P.obs i))^2*aj i := by
    rw [diag,(P.rows i).2]
  have nb := direct_physical_pattern_floor P tag l out U F Y aj (fun i=>ap _ _) dy off D.W D.pw D.kill
    D.O.val D.O.property.1 D.w D.wn (by rw [Xeq,aeq];exact D.spec) lp up np
    (fun i=>(mul_le_mul_of_nonneg_left (D.cap i) (inv_pos.mpr lp).le).trans nc) C
  have br := direct_bridge_physical_floor P l out np axes M mo w wn kp ub lp up bc C
  have hi := direct_group_dimension_price P l out U C
  have sc : (P.groups.card:ℝ)=(P.E.card:ℝ)+P.J.card := by exact_mod_cast card_union_of_disjoint P.dis
  let A₁ := directHS (1-C*directGroupRaw src l U)
  let B₁ := directHS (C*directGroupRaw src l (V*diagonal (fun i=>sqrt (w i))))
  let F₁ := directHS (C*directRaw src tag l F)
  let Y₁ := directHS (C*Y)
  change 2*L*A₁+B₁+F₁+Y₁≤H at pay
  change (r:ℝ)-P.E.card-P.J.card≤A₁ at hi
  change _+((r:ℝ)-P.groups.card)*L≤L*A₁+B₁ at br
  change (N:ℝ)*weightedGram D.w (directRowResolvent N u (((M.submatrix id (fun j=>axes (.inl j))).submatrix (P.address tag).rowMap id)ᵀ*D.O.val))+((r:ℝ)-P.E.card-P.J.card)*L≤L*A₁+F₁+Y₁ at nb
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hi (show 0≤2*L by positivity),pay,
      (direct_hs_nonneg _ : 0≤B₁),(direct_hs_nonneg _ : 0≤F₁),(direct_hs_nonneg _ : 0≤Y₁)]
  · rw [show (r:ℝ)-P.groups.card=(r:ℝ)-P.E.card-P.J.card by linarith only [sc]] at br
    linarith only [pay,nb,br]

end
end VolumePaper.MultiEnd

