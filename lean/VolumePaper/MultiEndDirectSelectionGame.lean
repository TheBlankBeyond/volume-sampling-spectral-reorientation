import VolumePaper.MultiEndDirectPhysicalWitness

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

/-- The exact finite game transfer. The physical head and bridge columns
belong to the same square; the conditional covariance packet is indexed by
the bounded group and subtype address alone. -/
theorem direct_selection_game {n k N r b d z y : ℕ} (kn : k≤n)
    (v : Fin n→ℝ) (vp : ∀i,0<v i) (axes : (Fin r⊕Fin b)≃Fin N)
    (M : Square N) (mo : Orthogonal M) (w : Fin b→ℝ) (wn : ∀i,0≤w i)
    (F : Fin N→Fin (d+1)→Fin z→ℝ) (a : Fin N→Fin (d+1)→ℝ) (ap : ∀g i,0≤a g i)
    {K Kc A L u : ℝ} (kp : 0≤K) (wb : ∀i,w i≤K)
    (lp : 0<L) (up : 0<u) (np : 0<N) (bc : L⁻¹*K≤(u/N)/2) (nc : L⁻¹*(Kc+A)≤(u/N)/2)
    (D : ∀p,DirectPacket p F a Kc A) (O : Square n) (ort : Orthogonal O)
    (group : Fin n→Fin N) (tag : Fin n→Fin (d+1)) (l : Fin n→ℝ)
    (realized : ∀I : Finset (Fin n),
      let U := M.submatrix id (fun i=>axes (.inl i))
      let V := M.submatrix id (fun i=>axes (.inr i))
      let s := fun x:I=>group x.val
      let j := fun x:I=>tag x.val
      let scale := fun x:I=>l x.val
      ∃(C : Matrix (Fin r) I ℝ) (Y : Matrix I (Fin y) ℝ),
      2*L*directHS (1-C*directGroupRaw s scale U)+
        directHS (C*directGroupRaw s scale (V*diagonal (fun i=>sqrt (w i))))+
        directHS (C*directRaw s j scale F)+directHS (C*Y)≤residual (orientation v O) I ∧
      (∀x:I,(Y*Yᵀ) x x=(scale x)^2*a (s x) (j x)) ∧ ∀x t:I,s x≠s t → (Y*Yᵀ) x t=0) :
    ∃p : DirectAddress (d+1) N,Disjoint p.E p.J ∧ 2*p.E.card+p.J.card≤k ∧
    let U := M.submatrix id (fun j=>axes (.inl j))
    let V := M.submatrix id (fun j=>axes (.inr j))
    let R := U.submatrix (directSetMap (p.E∪p.J)) id
    let B := V.submatrix (directSetMap (p.E∪p.J)) id
    let G := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (p.E∪p.J).card))⁻¹
    2*L*((r:ℝ)-p.E.card-p.J.card)≤x v k ∧
    (N:ℝ)*weightedGram w (Bᵀ*G*B)+
      (N:ℝ)*weightedGram (D p).w (directRowResolvent N u ((U.submatrix p.rowMap id)ᵀ*(D p).O.val))+
      2*L*((r:ℝ)-p.E.card-p.J.card)≤x v k := by
  classical
  obtain ⟨I,card,minim⟩ := direct_minimizing_observation kn v vp O ort
  let s (x : I) := group x.val
  let j (x : I) := tag x.val
  let scale (x : I) := l x.val
  obtain ⟨P⟩ := direct_rows_exist (univ : Finset I) s
  let p := P.address j
  obtain ⟨C,Y,cost,diag,off⟩ := realized I
  have zoff (i) (t : I) (ne:t≠P.obs i) : (Y*Yᵀ) (P.obs i) t=0 := by
    apply off
    exact fun eq=>ne (P.unique i t (mem_univ _) (eq.symm.trans (P.rows i).2))
  have out := direct_joint_observed s j scale P axes M mo w wn kp wb lp up np bc nc F a ap
    (D p) Y (fun i=>diag _) zoff C (cost.trans minim)
  refine ⟨p,P.dis,?_,out⟩
  simpa only [card_univ,Fintype.card_coe,card] using P.count

/-- Exact post-conditioning trace loss in the normalization of the group's
raw row Gram. The two variance errors are counted once at each singleton. -/
theorem direct_packet_mass {h N z : ℕ} (p : DirectAddress h N)
    (F : Fin N→Fin h→Fin z→ℝ) (a : Fin N→Fin h→ℝ) {K A S₁ S₂ ξ₁ ξ₂ : ℝ}
    (packet : DirectPacket p F a K A)
    (core : ∀g j,S₁-ξ₁≤N*∑k,(F g j k)^2)
    (fine : ∀g j,S₂-ξ₂≤N*a g j) :
    (p.J.card:ℝ)*(S₁+S₂-ξ₁-ξ₂)-(N:ℝ)*(p.E.card*h:ℕ)*K≤(N:ℝ)*(∑i,packet.w i) := by
  have raw (i : Fin p.J.card) := add_le_add (core (p.rowMap i) (p.tag (p.rowMap i)))
    (fine (p.rowMap i) (p.tag (p.rowMap i)))
  have summed := sum_le_sum (s:=univ) (fun i _=>raw i)
  have eq : (p.singleRows F*(p.singleRows F)ᵀ).trace=
      ∑i,∑k,(F (p.rowMap i) (p.tag (p.rowMap i)) k)^2 := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,DirectAddress.singleRows,pow_two]
  have low := mul_le_mul_of_nonneg_left packet.sum_lower (Nat.cast_nonneg N : (0:ℝ)≤N)
  rw [eq] at low
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,←mul_sum] at summed
  change _≤(N:ℝ)*(∑i,∑k,(F (p.rowMap i) (p.tag (p.rowMap i)) k)^2)+(N:ℝ)*(∑i,p.single a i) at summed
  linarith only [low,summed]

end
end VolumePaper.MultiEnd

