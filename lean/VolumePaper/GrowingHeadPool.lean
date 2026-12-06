import VolumePaper.GrowingHeadBarrierSelection
import VolumePaper.GrowingHeadBarrierParameters

namespace VolumePaper.ExpansionSpectralMean
open Matrix Finset VolumePaper.Model
noncomputable section

def weightedPoolMoment {n d : ℕ} (v : RMat n d) (p : Fin n → ℝ) : Square d :=
  ∑ i, p i • vecMulVec (v i) (v i)

private theorem poolMoment_update {n d : ℕ} (v : RMat n d) (p : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    weightedPoolMoment v (fun j => p j+(if j=i then t else 0)) =
      weightedPoolMoment v p+t • vecMulVec (v i) (v i) := by
  simp [weightedPoolMoment,add_smul,sum_add_distrib,ite_smul]

private theorem inv_scalar_eye {d : ℕ} {a : ℝ} (ha : a≠0) :
    (a • (1 : Square d))⁻¹=a⁻¹ • (1 : Square d) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.one_mul,mul_inv_cancel₀ ha,one_smul]

/-- The weighted sparsification used in the growing-head residual upper
bound. The same nonnegative weights occur in both matrices. -/
theorem growing_head_weighted_pool {n k m N : ℕ} (hk : 0<k) (hm : 0<m) (hn : k<N)
    (u : RMat n k) (v : RMat n m) (P : Square m) (hP : P.PosDef) (tr : P.trace=1)
    (parseval : ∑ i,vecMulVec (u i) (u i)=1)
    (cov : ∑ i,vecMulVec (v i) (v i)=P) {A : ℝ} (hA : 0<A)
    (cap : (A • (1 : Square m)-P).PosSemidef) :
    let s := Real.sqrt ((k:ℝ)/(N:ℝ))
    ∃ p : Fin n → ℝ, (∀ i,0≤p i) ∧ (univ.filter (fun i => 0<p i)).card≤N ∧
      (weightedPoolMoment u p-((N:ℝ)*(1-s)) • (1 : Square k)).PosDef ∧
      (((1+Real.sqrt ((N:ℝ)*A))^2/(1-s)) • (1 : Square m)-weightedPoolMoment v p).PosDef := by
  classical
  let s := Real.sqrt ((k:ℝ)/(N:ℝ))
  let z := Real.sqrt ((N:ℝ)*A)
  let e := (1-s)/(1+z)
  let δ := A/(1-s-e)
  obtain ⟨sp,s1,ep,dp,comp,low,high⟩ := joint_barrier_parameters hk hn hA
  change 0<s at sp
  change 0<e at ep
  let ℓ (j : ℕ) := -(k:ℝ)/s+(j:ℝ)
  let b (j : ℕ) := 1/e+(j:ℝ)*δ
  let C (p : Fin n → ℝ) (j : ℕ) := weightedPoolMoment u p-ℓ j • (1 : Square k)
  let F (p : Fin n → ℝ) (j : ℕ) := b j • (1 : Square m)-weightedPoolMoment v p
  have all (j : ℕ) : ∃ p : Fin n → ℝ, (∀ i,0≤p i) ∧ (univ.filter (fun i => 0<p i)).card≤j ∧
      (C p j).PosDef ∧ (F p j).PosDef ∧ (C p j)⁻¹.trace≤s ∧ (P*(F p j)⁻¹).trace≤e := by
    induction j with
    | zero =>
        let p : Fin n → ℝ := 0
        have k' : 0<(k:ℝ) := by exact_mod_cast hk
        have c : C p 0=((k:ℝ)/s) • (1 : Square k) := by
          simp [C,p,weightedPoolMoment,ℓ,neg_div,neg_smul]
        have f : F p 0=(1/e) • (1 : Square m) := by simp [F,p,b,weightedPoolMoment]
        refine ⟨p,fun _ => le_rfl,by simp [p],?_,?_,?_,?_⟩
        · rw [c]
          exact Matrix.PosDef.one.smul (div_pos k' sp)
        · rw [f]
          exact Matrix.PosDef.one.smul (one_div_pos.mpr ep)
        · rw [c,inv_scalar_eye (div_pos k' sp).ne',trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
          exact le_of_eq (by field_simp [sp.ne',k'.ne'])
        · rw [f,inv_scalar_eye (one_div_pos.mpr ep).ne',Matrix.mul_smul,Matrix.mul_one,
            trace_smul,smul_eq_mul,tr,mul_one,one_div,inv_inv]
    | succ j ih =>
        obtain ⟨p,pn,pc,hC,hF,hst,het⟩ := ih
        obtain ⟨i,t,tp,step⟩ := growing_head_common_step hk hm u v P hP parseval cov
          (C p j) (F p j) hC hF hst s1 het dp cap comp.le
        let q (r : Fin n) := p r+(if r=i then t else 0)
        have qn r : 0≤q r := by
          dsimp only [q]
          apply add_nonneg (pn r)
          split_ifs
          · exact tp.le
          · exact le_rfl
        have qc : (univ.filter (fun i => 0<q i)).card≤j+1 := by
          have sub : univ.filter (fun i => 0<q i) ⊆ insert i (univ.filter (fun i => 0<p i)) := by
            intro r hr
            by_cases eq : r=i
            · subst r; exact mem_insert_self _ _
            · apply mem_insert_of_mem
              have p' : 0<q r := (mem_filter.mp hr).2
              simpa [q,eq] using p'
          exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (Nat.add_le_add_right pc 1))
        have c : C q (j+1)=C p j-1+t • vecMulVec (u i) (u i) := by
          simp only [C,q,poolMoment_update,ℓ,Nat.cast_add,Nat.cast_one,←add_assoc,add_smul,one_smul]
          abel
        have f : F q (j+1)=F p j+δ • (1 : Square m)-t • vecMulVec (v i) (v i) := by
          simp only [F,q,poolMoment_update,b,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc,add_smul]
          abel
        refine ⟨q,qn,qc,?_⟩
        rw [c,f]
        exact step
  obtain ⟨p,pn,pc,h₁,h₂,_,_⟩ := all N
  refine ⟨p,pn,pc,?_,?_⟩
  · change (weightedPoolMoment u p-((N:ℝ)*(1-s)) • (1 : Square k)).PosDef
    rw [←low]
    exact h₁
  · change (((1+z)^2/(1-s)) • (1 : Square m)-weightedPoolMoment v p).PosDef
    rw [←high]
    exact h₂

#print axioms growing_head_weighted_pool

end
end VolumePaper.ExpansionSpectralMean
