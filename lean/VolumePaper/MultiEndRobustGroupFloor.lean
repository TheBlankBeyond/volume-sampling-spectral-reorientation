import VolumePaper.MultiEndPhysicalKernel
import VolumePaper.MultiEndHidden
import VolumePaper.MultiEndGroupObservations
import VolumePaper.MultiEndRidge

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.ProjectorLimit
open scoped BigOperators

def RobustFrameFloor {t : ℕ} (U : RMat (4*t) t) (l : ℕ) (Z : ℝ) : Prop :=
  ∀p : GaussianNestedPair t,p.val.1.card≤l → p.val.1.card+p.val.2.card≤t+l →
    let E := p.val.1
    let D := p.val.2
    ∃V : RMat t (t-E.card),Parseval V ∧ U.submatrix (fun e : E => e.val) id*V=0 ∧
      let M := U.submatrix (fun i => (D.equivFin.symm i).val) id*V
      (Mᵀ*M).PosDef ∧ Z≤(Mᵀ*M)⁻¹.trace

/-- Every observed physical set spends either a full unobserved head or
the quantitative ridge cost for the singly visited groups after granting
the repeated groups for free. -/
theorem observed_robust_group_floor {n t l : ℕ} (w : Fin n → ℝ) (wp : ∀j,0<w j)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (d : Fin (4*t) → ℕ) (axes : Fin t ⊕ (Σ i,Fin (d i)) ↪ Fin n)
    (A : Finset I) (src : I → Fin (4*t)) (z : I → ℝ) (U : RMat (4*t) t)
    {L η Z : ℝ} (lp : 0<L) (np : 0<η) (zp : 0≤Z) (room : l≤t)
    (count : A.card≤t+l) (frame : RobustFrameFloor U l Z)
    (prior : ∀j,L≤w (axes (.inl j)))
    (sig : ∀(x : I) j,O x (axes (.inl j))=if x∈A then z x*U (src x) j else 0)
    (noise : ∀(x : I) i a,O x (axes (.inr ⟨i,a⟩))≠0 → x∈A ∧ src x=i)
    (var : ∀x∈A,η*(z x)^2≤∑a,w (axes (.inr ⟨src x,a⟩))*(O x (axes (.inr ⟨src x,a⟩)))^2) :
    min L (η*Z/(1+η*Z/L))≤∑j : Fin t,∑k,w k*((if axes (.inl j)=k then 1 else 0)-
      ∑x : I,C (axes (.inl j)) x*O x k)^2 := by
  classical
  obtain ⟨E,D,dis,cov,twice,obs,mem,uniq,out⟩ := split_group_observations A src
  let S := A.image src
  have sc : E.card+D.card=S.card := by rw [←card_union_of_disjoint dis,cov]
  by_cases fits : t≤S.card
  · have el : E.card≤l := by omega
    let p : GaussianNestedPair t := ⟨(E,D),dis,by dsimp only; omega,by dsimp only; omega⟩
    obtain ⟨V,pv,kills,pd,inv⟩ := frame p el (by dsimp only [p]; omega)
    let en (i : Fin D.card) := (D.equivFin.symm i).val
    let g : Fin D.card ↪ Fin (4*t) := D.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let modes := ((Function.Embedding.refl (Fin t)).sumMap (g.sigmaMap (fun _ => Function.Embedding.refl _))).trans axes
    let M := U.submatrix en id*V
    change (Mᵀ*M).PosDef at pd
    change Z≤(Mᵀ*M)⁻¹.trace at inv
    have pay := physical_kernel_posterior w wp O I C (fun i => d (en i)) modes obs
      (fun i => z (obs i)) (U.submatrix en id) V pv lp np prior
    have head (i) (j) : O (obs i) (modes (.inl j))=z (obs i)*U (en i) j := by
      rw [show modes (.inl j)=axes (.inl j) from rfl,sig,if_pos (mem i).1,(mem i).2]
    have kill (x : I) (no : x∉Set.range obs) (j) : ∑a,O x (modes (.inl a))*V a j=0 := by
      by_cases hx : x∈A
      · have he := out x hx no
        have hh := congrFun (congrFun kills ⟨src x,he⟩) j
        change (∑a,U (src x) a*V a j)=0 at hh
        simp only [show ∀a,modes (.inl a)=axes (.inl a) from fun _ => rfl,sig,if_pos hx,
          mul_assoc,←Finset.mul_sum,hh,mul_zero]
      · simp only [show ∀a,modes (.inl a)=axes (.inl a) from fun _ => rfl,sig,if_neg hx,zero_mul,sum_const_zero]
    have sep (i a) (x : I) (ne : x≠obs i) : O x (modes (.inr ⟨i,a⟩))=0 := by
      by_contra nz
      exact ne (uniq i x (noise x (en i) a nz).1 (noise x (en i) a nz).2)
    have variance (i) : η*(z (obs i))^2≤∑a,w (modes (.inr ⟨i,a⟩))*(O (obs i) (modes (.inr ⟨i,a⟩)))^2 := by
      have hh := var (obs i) (mem i).1
      rw [(mem i).2] at hh
      exact hh
    have lower := pay head kill sep variance
    have scaled : η*Z≤(η⁻¹ • (Mᵀ*M))⁻¹.trace := by
      rw [VolumePaper.Design.inv_smul_real _ (inv_ne_zero np.ne') ((Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit).ne_zero,trace_smul,inv_inv]
      exact mul_le_mul_of_nonneg_left inv np.le
    have budget := nonsingular_resolvent (pd.smul (inv_pos.mpr np)) (mul_nonneg np.le zp) scaled (inv_pos.mpr lp)
    apply (min_le_right _ _).trans (le_trans _ lower)
    simpa only [div_eq_inv_mul] using budget
  · let en := A.equivFin.symm
    let inc : Fin A.card ↪ I := en.toEmbedding.trans (Function.Embedding.subtype _)
    let X : RMat A.card t := fun i j => z (inc i)*U (src (inc i)) j
    let Q : RMat S.card t := U.submatrix (fun i => (S.equivFin.symm i).val) id
    obtain ⟨b,hb,null⟩ := short_block_kernel Q (by omega)
    have unseen : X*ᵥb=0 := by
      funext i
      let s : S := ⟨src (inc i),mem_image_of_mem src (en i).property⟩
      have hh := congrFun null (S.equivFin s)
      change (∑a,U ((S.equivFin.symm (S.equivFin s)).val) a*b a)=0 at hh
      simp only [Equiv.symm_apply_apply] at hh
      change (∑a,(z (inc i)*U (src (inc i)) a)*b a)=0
      simp only [mul_assoc,←mul_sum,show (∑a,U (src (inc i)) a*b a)=0 from hh,mul_zero]
    apply (min_le_left _ _).trans
    apply physical_hidden_block w wp O I C (Function.Embedding.inl.trans axes) inc X lp prior _ _ ⟨b,hb,unseen⟩
    · intro i j
      exact (sig (inc i) j).trans (if_pos (en i).property)
    · intro x no j
      have miss : x∉A := by
        intro hx
        exact no ⟨en.symm ⟨x,hx⟩,congrArg Subtype.val (en.apply_symm_apply ⟨x,hx⟩)⟩
      exact (sig x j).trans (if_neg miss)

#print axioms observed_robust_group_floor
end VolumePaper.MultiEnd
