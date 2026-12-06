import VolumePaper.MultiEndDirectLocalFactors
import VolumePaper.MultiEndDirectContrastRows
import VolumePaper.MultiEndDirectPhysicalWitness

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

def directAxisMap {N d r b p y n : ℕ} (axes : (Fin r⊕Fin b)≃Fin N)
    (labels : DirectCells d N≃Fin p) (m : Fin p→ℕ) (z : Fin y≃(Σi,Fin (m i)))
    (f : (Fin p⊕(Σi,Fin (m i)))≃Fin n) :
    (Fin r⊕(Fin b⊕(Fin (N*d)⊕Fin y)))≃Fin n :=
  (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr ((Equiv.sumCongr axes (Equiv.refl _)).trans (directCoreAxes.trans labels)) z).trans f))

def directLocalVar {N d p : ℕ} (labels : DirectCells d N≃Fin p) (m : Fin p→ℕ)
    (w : ∀i,Fin (m i)→ℝ) (g : Fin N) (t : Fin (d+1)) :=
  ((d+1:ℕ):ℝ)*∑j,w (labels (t,g)) j

/-- Physical coordinates and all four latent sources in an actual orientation
of the prescribed positive spectrum. The DCT and conditional pattern data
were fixed before choosing the head/bridge square M. -/
theorem direct_flattened_realization {N d r b p y n : ℕ} (axes : (Fin r⊕Fin b)≃Fin N)
    (labels : DirectCells d N≃Fin p) (m : Fin p→ℕ)
    (e : (Σi,Fin (m i+1))≃Fin n) (f : (Fin p⊕(Σi,Fin (m i)))≃Fin n)
    (z : Fin y≃(Σi,Fin (m i))) (P : Square (d+1)) (Q : Fin d→Square N)
    (po : Orthogonal P) (pflat : ∀a,P a 0=(sqrt (d+1:ℕ))⁻¹) (qo : ∀j,Orthogonal (Q j))
    (M : Square N) (mo : Orthogonal M) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (wB : Fin b→ℝ) (wb : ∀j,0≤wB j) (wC : Fin d→Fin N→ℝ) (wc : ∀j i,0≤wC j i)
    (wD : ∀i,Fin (m i)→ℝ) (wd : ∀i j,0<wD i j) (L : ℝ)
    (bh : ∀i,2*L≤v (f (.inl (labels (0,axes (.inl i))))))
    (bb : ∀i,wB i≤v (f (.inl (labels (0,axes (.inr i))))))
    (cc : ∀j i,wC j i≤v (f (.inl (labels (j.succ,i)))))
    (dd : ∀i j,wD i j≤v (f (.inr ⟨i,j⟩))) :
    let U := M.submatrix id (fun j=>axes (.inl j))
    let V := M.submatrix id (fun j=>axes (.inr j))
    let F := directContrastRows P Q wC
    let a := directLocalVar labels m wD
    let group := fun x : Fin n=>(labels.symm (e.symm x).1).2
    let tag := fun x : Fin n=>(labels.symm (e.symm x).1).1
    ∃O : Square n,Orthogonal O ∧ ∃l : Fin n→ℝ,∀I : Finset (Fin n),
      let s := fun x:I=>group x.val
      let j := fun x:I=>tag x.val
      let scale := fun x:I=>l x.val
      ∃(C : Matrix (Fin r) I ℝ) (Y : Matrix I (Fin y) ℝ),
      2*L*directHS (1-C*directGroupRaw s scale U)+
        directHS (C*directGroupRaw s scale (V*diagonal (fun i=>sqrt (wB i))))+
        directHS (C*directRaw s j scale F)+directHS (C*Y)≤residual (orientation v O) I ∧
      (∀x:I,(Y*Yᵀ) x x=(scale x)^2*a (s x) (j x)) ∧ ∀x t:I,s x≠s t → (Y*Yᵀ) x t=0 := by
  let Q' : Fin (d+1)→Square N := Fin.cons M Q
  have qo' : ∀j,Orthogonal (Q' j) := Fin.cases mo qo
  obtain ⟨O,H,ort,_,sig,on,off,mass⟩ := direct_flattened_piles labels m wD wd e f P Q' po qo'
  let l (x : Fin n) := H (e.symm x).1 (e.symm x).2 0 / sqrt (d+1:ℕ)
  let key := directAxisMap axes labels m z f
  let tD := fun j=>wD (z j).1 (z j).2
  let tC := directContrastWeight wC
  let U := M.submatrix id (fun i=>axes (.inl i))
  let V := M.submatrix id (fun i=>axes (.inr i))
  have hp : (0:ℝ)<(d+1:ℕ) := by positivity
  have sp : 0<sqrt (d+1:ℕ) := sqrt_pos.mpr hp
  refine ⟨O,ort,l,fun I=>?_⟩
  let s (x : I) := (labels.symm (e.symm x.val).1).2
  let j (x : I) := (labels.symm (e.symm x.val).1).1
  let scale (x : I) := l x.val
  obtain ⟨C,est⟩ := direct_physical_head_sources v vp O ort I key.toEmbedding wB tC tD
    wb (fun k=>wc _ _) (fun k=>(wd _ _).le) L bh bb (fun k=>cc _ _) (fun k=>dd _ _)
  let Y := directNoiseFactor O I (fun j=>f (.inr (z j))) tD
  refine ⟨C,Y,?_,?_,?_⟩
  · have ev (x : I) (q : Fin (d+1)) (t : Fin N) :
        O x.val (f (.inl (labels (q,t))))=H (e.symm x.val).1 (e.symm x.val).2 0*(P (j x) q*Q' q (s x) t) := by
      have h := sig (j x) q (s x) t
      have eq : labels (j x,s x)=(e.symm x.val).1 := by simp [j,s]
      rw [eq] at h
      simpa only [Sigma.eta,Equiv.apply_symm_apply] using h (e.symm x.val).2
    have hd : O.submatrix (fun i:I=>i.val) (fun t=>key (.inl t))=directGroupRaw s scale U := by
      ext x t
      change O x.val (f (.inl (labels (0,axes (.inl t)))))=_
      rw [ev,pflat];simp [directGroupRaw,scale,l,U,Q',div_eq_mul_inv,mul_assoc]
    have be : directNoiseFactor O I (fun t=>key (.inr (.inl t))) wB=
        directGroupRaw s scale (V*diagonal (fun i=>sqrt (wB i))) := by
      ext x t;change O x.val (f (.inl (labels (0,axes (.inr t)))))*sqrt (wB t)=_
      rw [ev,pflat];simp [directGroupRaw,scale,l,V,Q',Matrix.mul_diagonal,div_eq_mul_inv,mul_assoc]
    have co : directNoiseFactor O I (fun t=>key (.inr (.inr (.inl t)))) tC=
        directRaw s j scale (directContrastRows P Q wC) := by
      ext x k
      obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective k
      change O x.val (f (.inl (labels ((finProdFinEquiv.symm (finProdFinEquiv (i,t))).2.succ,
        (finProdFinEquiv.symm (finProdFinEquiv (i,t))).1))))*sqrt (tC (finProdFinEquiv (i,t)))=_
      simp only [Equiv.symm_apply_apply,ev,Q',Fin.cons_succ,directRaw,directContrastRows,
        tC,directContrastWeight,scale,l,sqrt_mul hp.le]
      field_simp [sp.ne']
    dsimp only at est ⊢
    change 2*L*directHS (1-C*O.submatrix (fun i:I=>i.val) (fun t=>key (.inl t)))+directHS (C*directNoiseFactor O I (fun t=>key (.inr (.inl t))) wB)+directHS (C*directNoiseFactor O I (fun t=>key (.inr (.inr (.inl t)))) tC)+directHS (C*Y)≤_ at est
    rw [hd,be,co] at est
    exact est
  · intro x
    have hd := (direct_local_pile_gram m wD (fun i j=>(wd i j).le) e f z O H on off
      (fun i a=>(mass i a).2) I).1 x
    rw [hd]
    simp only [directLocalVar,s,j,Prod.mk.eta,Equiv.apply_symm_apply,scale,l,div_pow,sq_sqrt hp.le]
    field_simp [hp.ne']
    exact congrArg (fun i=>H (e.symm x.val).1 (e.symm x.val).2 0 ^ 2 * ∑t,wD i t) (labels.apply_symm_apply (e.symm x.val).1).symm
  · intro x t neq
    apply (direct_local_pile_gram m wD (fun i j=>(wd i j).le) e f z O H on off
      (fun i a=>(mass i a).2) I).2 x t
    exact fun eq=>neq (congrArg (fun i=>(labels.symm i).2) eq)

end
end VolumePaper.MultiEnd



