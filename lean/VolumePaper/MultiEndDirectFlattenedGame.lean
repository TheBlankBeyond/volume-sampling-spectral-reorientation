import VolumePaper.MultiEndDirectPhysicalLayout
import VolumePaper.MultiEndDirectSelectionGame

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 150000
set_option diagnostics true
set_option maxRecDepth 4000

/-- Finite physical transfer for an arbitrary positive prescribed spectrum,
with the contrast and local noise tests fixed ahead of the joint Haar frame.
Here L is the half-head floor. The original physical observations, the
minimizing estimator and all reveal kernels have been eliminated. -/
theorem direct_flattened_game {N d r b p y n k : ℕ} (np : 0<N) (kn : k≤n)
    (axes : (Fin r⊕Fin b)≃Fin N) (labels : DirectCells d N≃Fin p) (m : Fin p→ℕ)
    (e : (Σi,Fin (m i+1))≃Fin n) (f : (Fin p⊕(Σi,Fin (m i)))≃Fin n)
    (z : Fin y≃(Σi,Fin (m i))) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (wB : Fin b→ℝ) (wb : ∀j,0≤wB j) (wC : Fin d→Fin N→ℝ) (wc : ∀j i,0≤wC j i)
    (wD : ∀i,Fin (m i)→ℝ) (wd : ∀i j,0<wD i j) {L u K A lo S η : ℝ}
    (lp : 0<L) (up : 0<u) (kp : 0≤K) (Bcap : ∀i,wB i≤K) (Ccap : ∀j i,wC j i≤K)
    (bc : L⁻¹*K≤(u/N)/2) (nc : L⁻¹*(((d+1:ℕ):ℝ)*K+A)≤(u/N)/2)
    (low : ∀j,lo≤∑i,wC j i) (high : ∀j,(∑i,wC j i)≤lo+K)
    (localLow : ∀g a,S-η≤N*directLocalVar labels m wD g a)
    (localCap : ∀g a,directLocalVar labels m wD g a≤A)
    (bh : ∀i,2*L≤v (f (.inl (labels (0,axes (.inl i))))))
    (bb : ∀i,wB i≤v (f (.inl (labels (0,axes (.inr i))))))
    (cc : ∀j i,wC j i≤v (f (.inl (labels (j.succ,i)))))
    (dd : ∀i j,wD i j≤v (f (.inr ⟨i,j⟩))) :
    let a := directLocalVar labels m wD
    ∃(F : Fin N→Fin (d+1)→Fin (N*d)→ℝ)
      (D : ∀p₀ : DirectAddress (d+1) N,DirectPacket p₀ F a (((d+1:ℕ):ℝ)*K) A),
      (∀p₀ : DirectAddress (d+1) N,(p₀.J.card:ℝ)*((∑j,∑i,wC j i)+S-d*K-η)-
        (N:ℝ)*(p₀.E.card*(d+1):ℕ)*(((d+1:ℕ):ℝ)*K)≤N*(∑i,(D p₀).w i)) ∧
      ∀M : Square N,Orthogonal M → ∃p₀ : DirectAddress (d+1) N,
      Disjoint p₀.E p₀.J ∧ 2*p₀.E.card+p₀.J.card≤k ∧
      let U := M.submatrix id (fun j=>axes (.inl j))
      let V := M.submatrix id (fun j=>axes (.inr j))
      let R := U.submatrix (directSetMap (p₀.E∪p₀.J)) id
      let B := V.submatrix (directSetMap (p₀.E∪p₀.J)) id
      let G := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (p₀.E∪p₀.J).card))⁻¹
      2*L*((r:ℝ)-p₀.E.card-p₀.J.card)≤x v k ∧
      (N:ℝ)*weightedGram wB (Bᵀ*G*B)+
        (N:ℝ)*weightedGram (D p₀).w (directRowResolvent N u ((U.submatrix p₀.rowMap id)ᵀ*(D p₀).O.val))+
        2*L*((r:ℝ)-p₀.E.card-p₀.J.card)≤x v k := by
  classical
  obtain ⟨P,Q,po,pflat,punit,qo,qdiag,_⟩ := direct_subtype_core np wC
  let F := directContrastRows P Q wC
  let a := directLocalVar labels m wD
  let Kc := ((d+1:ℕ):ℝ)*K
  have ap (g j) : 0≤a g j := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun i _=>(wd _ _).le))
  have cap (p₀ : DirectAddress (d+1) N) := direct_contrast_caps labels P Q po qo wC wc kp Ccap p₀
  have packets : Nonempty (∀p₀ : DirectAddress (d+1) N,DirectPacket p₀ F a Kc A) := by
    refine ⟨fun p₀=>Classical.choice (direct_packet_exists p₀ F a Kc A ap localCap
      (mul_nonneg (Nat.cast_nonneg _) kp) (cap p₀).1 (cap p₀).2)⟩
  obtain ⟨D⟩ := packets
  refine ⟨F,D,?_,?_⟩
  · intro p₀
    exact direct_packet_mass p₀ F a (D p₀) (direct_contrast_floor np P Q wC wc qdiag punit low high) localLow
  intro M mo
  obtain ⟨O,ort,l,phys⟩ := direct_flattened_realization axes labels m e f z P Q po pflat qo M mo
    v vp wB wb wC wc wD wd L bh bb cc dd
  exact direct_selection_game kn v vp axes M mo wB wb F a ap kp Bcap lp up np bc nc D O ort
    (fun x=>(labels.symm (e.symm x).1).2) (fun x=>(labels.symm (e.symm x).1).1) l phys

#print axioms direct_flattened_game
end
end VolumePaper.MultiEnd



