import VolumePaper.MultiEndDirectOrientation
import VolumePaper.PairEndDirectCorrection

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- One real physical orientation realizes the prescribed signal covariance
and normalized group noise on all cross-group selections simultaneously. Each
chosen row may be any physical label in its group. -/
theorem physical_grouped_covariances {N n : ℕ} (d : Fin N → ℕ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin N ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (v : Fin n → ℝ) (hv : ∀i,0<v i) (V : Square N) (hV : Orthogonal V) :
    ∃ (O : Square n) (c : ∀i,Fin (d i+1) → ℝ),Orthogonal O ∧ (∀i j,c i j≠0) ∧
      (∀i a k,O (e ⟨i,a⟩) (f (.inl k))=c i a*V i k) ∧
      ∀ (k : ℕ) (g : Fin k ↪ Fin N) (r : ∀i,Fin (d (g i)+1)) (signal : Fin N → ℝ),
        let q := fun j : Fin n => (f.symm j).elim signal (fun a => v (f (.inr a)))
        let z := fun i => e ⟨g i,r i⟩
        let C := diagonal (fun i => c (g i) (r i))
        let W := V.submatrix g id
        let T := fun i => ∑a : Fin (d (g i)),v (f (.inr ⟨g i,a⟩))
        (orientation q O).submatrix z z=C*(W*diagonal signal*Wᵀ+diagonal T)*C := by
  let u (i : Fin N) (j : Fin (d i)) := v (f (.inr ⟨i,j⟩))
  obtain ⟨O,V',P,ho,_,_,frame,head,own,cross,noise⟩ := MultiEnd.orient_noise_piles d u
    (fun _ _ => hv _) e f (Function.Embedding.refl _) V hV
  refine ⟨O,fun i a => P i a 0,ho,fun i j => (noise i j).1,?_,?_⟩
  · intro i a k
    rw [head,show V' i k=V i k from frame i k]
  · intro k g r signal
    let z (i : Fin k) := e ⟨g i,r i⟩
    let c (i : Fin k) := P (g i) (r i) 0
    let T (i : Fin k) := ∑a : Fin (d (g i)),u (g i) a
    let W := V.submatrix g id
    let q := fun j : Fin n => (f.symm j).elim signal (fun a => v (f (.inr a)))
    have hc i a : O (z i) (f (.inl a))=c i*V (g i) a := by
      rw [show z i=e ⟨g i,r i⟩ from rfl,head,show V' (g i) a=V (g i) a from frame _ _]
    have tail (i j : Fin k) :
        (∑h : Σ l, Fin (d l), O (z i) (f (.inr h))*v (f (.inr h))*O (z j) (f (.inr h)))=
          if i=j then c i^2*T i else 0 := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single (g i)]
      · by_cases eq : i=j
        · subst j
          simp only [if_true]
          have own' a : O (z i) (f (.inr ⟨g i,a⟩))=P (g i) (r i) a.succ := own _ _ _
          simp_rw [own']
          have N := (noise (g i) (r i)).2
          dsimp only [c,T,u] at *
          convert N using 1
          · apply sum_congr rfl; intros; ring
          · ring
        · simp only [if_neg eq]
          apply sum_eq_zero
          intro a _
          rw [show O (z j) (f (.inr ⟨g i,a⟩))=0 from cross _ _ (fun h => eq (g.injective h).symm) _ _]
          ring
      · intro l _ ne
        apply sum_eq_zero
        intro a _
        rw [show O (z i) (f (.inr ⟨l,a⟩))=0 from cross _ _ ne.symm _ _]
        ring
      · simp
    change (orientation q O).submatrix z z=diagonal c*(W*diagonal signal*Wᵀ+diagonal T)*diagonal c
    ext i j
    rw [submatrix_apply,pairtail_orient_entry,←f.sum_comp,Fintype.sum_sum_type]
    simp only [q,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,hc,tail,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,W,submatrix_apply,id_eq,diagonal_apply]
    simp_rw [show ∀a,(c i*V (g i) a)*signal a*(c j*V (g j) a)=c i*((V (g i) a*signal a)*V (g j) a)*c j by intros; ring,
      ←sum_mul,←mul_sum]
    by_cases eq : i=j <;> simp [eq] <;> ring

end
end VolumePaper.PairEnd
