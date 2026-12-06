import VolumePaper.PairEndDirectCovFloor
import VolumePaper.PairEndDirectEqualize
import VolumePaper.PairEndDirectGroupedOrbit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

private theorem cancel_spectral_row_scaling {r : ℕ} (C X G : Square r) (hc : C.det≠0) :
    (C*X)⁻¹*(C*G*Cᵀ)*(C*X)⁻¹ᵀ=X⁻¹*G*X⁻¹ᵀ := by
  have p : C⁻¹*C=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc)
  have q : Cᵀ*C⁻¹ᵀ=1 := by rw [←transpose_mul,p,transpose_one]
  rw [Matrix.mul_inv_rev,transpose_mul]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc C⁻¹ C,p,Matrix.one_mul,
    ←Matrix.mul_assoc Cᵀ C⁻¹ᵀ,q]

/-- One original-spectrum orientation equalizes the actual interpolation
trace for all cross-group selections. The reserve signal has eigenvalue A.
Each cross group may contribute any of its physical rows. -/
theorem physical_equalized_group_spectrum {r n : ℕ} (hr : 2<r+1) (d : Fin (r+1) → ℕ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin (r+1) ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (v : Fin n → ℝ) (vp : ∀i,0<v i) (A : ℝ) (reserve : v (f (.inl (Fin.last r)))=A)
    (mass : A+(∑i,∑j : Fin (d i),v (f (.inr ⟨i,j⟩)))=1)
    (g₀ : ℝ) (gp : 0≤g₀) (loads : ∀i,g₀≤∑j : Fin (d i),v (f (.inr ⟨i,j⟩))) :
    let t (i : Fin (r+1)) := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
    let q := fun j : Fin n => (f.symm j).elim (fun h => if h=Fin.last r then A else 0)
      (fun p => v (f (.inr p)))
    ∃ (z : ℝ) (O : Square n) (V : Square (r+1)) (c : ∀i,Fin (d i+1) → ℝ),
      0<z ∧ (∑i,(A+t i)/(z+2*(A+t i)))=1 ∧ Orthogonal O ∧ Orthogonal V ∧
      (∀i a k,O (e ⟨i,a⟩) (f (.inl k))=c i a*V i k) ∧
      ∀ (l : Fin (r+1)) (row : ∀j : Fin r,Fin (d (l.succAbove j)+1)),
        let obs := fun j => e ⟨l.succAbove j,row j⟩
        let X := O.submatrix obs (fun j : Fin r => f (.inl j.castSucc))
        let T := (orientation q O).submatrix obs obs
        let Q := X⁻¹*T*X⁻¹ᵀ
        X.det≠0 ∧ Q.trace=1+z ∧ (Q-g₀ • 1).PosSemidef := by
  let t (i : Fin (r+1)) := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
  let Y (i : Fin (r+1)) := A+t i
  have ap : 0<A := reserve ▸ vp _
  have yp i : 0<Y i := add_pos_of_pos_of_nonneg ap (sum_nonneg (fun j _ => (vp _).le))
  obtain ⟨z,zp,root,s,sp,sumS,eqz⟩ := equalizing_group_loads hr Y yp
  obtain ⟨V,vorth,col,inter⟩ := equalized_group_interpolation t s A z sp sumS mass eqz
  obtain ⟨O,c,ho,nz,head,cov⟩ := physical_grouped_covariances d e f v vp V vorth
  refine ⟨z,O,V,c,zp,root,ho,vorth,head,?_⟩
  intro l row
  let g := l.succAboveEmb
  let w := fun i => V (g i) (Fin.last r)
  let X := V.submatrix g Fin.castSucc
  let C := diagonal (fun i => c (g i) (row i))
  let sig := fun h : Fin (r+1) => if h=Fin.last r then A else 0
  let q := fun j : Fin n => (f.symm j).elim sig (fun p => v (f (.inr p)))
  let obs := fun j => e ⟨g j,row j⟩
  let G := A • vecMulVec w w+diagonal (t ∘ g)
  have dg : C.det≠0 := by
    rw [show C=diagonal _ from rfl,det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => nz _ _)
  have W : O.submatrix obs (fun j : Fin r => f (.inl j.castSucc))=C*X := by
    ext i j
    simp only [obs,submatrix_apply,head,C,diagonal_mul,X,id_eq]
  have signal : (V.submatrix g id)*diagonal sig*(V.submatrix g id)ᵀ=A • vecMulVec w w := by
    ext i j
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal,transpose_apply,sig,submatrix_apply,w,
      smul_eq_mul,vecMulVec_apply,mul_ite,ite_mul,mul_assoc,mul_comm,mul_left_comm]
  have trueCov : (orientation q O).submatrix obs obs=C*G*Cᵀ := by
    have h := cov r g row sig
    change (orientation q O).submatrix obs obs=C*((V.submatrix g id)*diagonal sig*(V.submatrix g id)ᵀ+diagonal (t ∘ g))*C at h
    simpa only [signal,G,C,diagonal_transpose] using h
  obtain ⟨H,tr⟩ := inter l
  change X.det≠0 at H
  change (X⁻¹*G*X⁻¹ᵀ).trace=1+z at tr
  change (O.submatrix obs (fun j : Fin r => f (.inl j.castSucc))).det≠0 ∧ _
  rw [W,det_mul]
  refine ⟨mul_ne_zero dg H,?_⟩
  let P := O.submatrix obs (fun j : Fin r => f (.inl j.castSucc))
  let Q := X⁻¹*G*X⁻¹ᵀ
  have gram : X*Xᵀ=1-vecMulVec w w := by
    ext i j
    have H := congrArg (fun M : Square (r+1) => M (g i) (g j))
      (show V*Vᵀ=1 from mul_eq_one_comm.mp vorth)
    change (∑a,V (g i) a*V (g j) a)=(1:Square (r+1)) _ _ at H
    rw [Fin.sum_univ_castSucc] at H
    simp only [Matrix.one_apply,g.injective.eq_iff] at H
    change (∑a : Fin r,V (g i) a.castSucc*V (g j) a.castSucc)=
      (1:Square r) i j-V (g i) (Fin.last r)*V (g j) (Fin.last r)
    simpa only [eq_sub_iff_add_eq,Matrix.one_apply] using H
  have floor : (Q-g₀ • 1).PosSemidef := group_covariance_floor X w (t ∘ g) A g₀ ap.le gp
    (fun i => loads _) H gram
  change (P⁻¹*(orientation q O).submatrix obs obs*P⁻¹ᵀ).trace=1+z ∧
    (P⁻¹*(orientation q O).submatrix obs obs*P⁻¹ᵀ-g₀ • 1).PosSemidef
  rw [show P=C*X from W,trueCov,cancel_spectral_row_scaling C X G dg]
  exact ⟨tr,floor⟩

end
end VolumePaper.PairEnd
