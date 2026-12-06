import VolumePaper.MultiEndGaussianPaddedRidge
import VolumePaper.MultiEndRobustGroupFloor

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

def PaddedRidgeFrame {t : ℕ} (U : RMat (4*t) t) (h : ℕ) : Prop :=
  ∀E D : Finset (Fin (4*t)), Disjoint E D → E.card≤t →
    let v := t-E.card
    ∃V : RMat t v,Parseval V ∧ U.submatrix (fun e : E => e.val) id*V=0 ∧
      let M := U.submatrix (fun i => (D.equivFin.symm i).val) id*V
      ∀L η B : ℝ,0<L → 0<η → (L⁻¹ • (1 : Square v)+η⁻¹ • (Mᵀ*M))⁻¹.trace≤B →
        ((t:ℝ)/128*η)*((v:ℝ)-h-B*L⁻¹)≤(7/2:ℝ)*B*((D.card-v:ℕ)+h+B*L⁻¹)

/-- The support-line ridge bound holds for arbitrary observed group
multiplicities and directly for the actual head errors, including the
case with fewer than t distinct observed labels. -/
theorem observed_ridge_group_budget {n t h : ℕ} (w : Fin n → ℝ) (wp : ∀j,0<w j)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (d : Fin (4*t) → ℕ) (axes : Fin t ⊕ (Σ i,Fin (d i)) ↪ Fin n)
    (A : Finset I) (src : I → Fin (4*t)) (z : I → ℝ) (U : RMat (4*t) t)
    {L η H b : ℝ} (lp : 0<L) (np : 0<η) (hn : 0≤H) (bn : 0≤b) (room : b≤t)
    (count : (A.card:ℝ)≤t+b) (frame : PaddedRidgeFrame U h)
    (prior : ∀j,L≤w (axes (.inl j)))
    (sig : ∀(x : I) j,O x (axes (.inl j))=if x∈A then z x*U (src x) j else 0)
    (noise : ∀(x : I) i a,O x (axes (.inr ⟨i,a⟩))≠0 → x∈A ∧ src x=i)
    (var : ∀x∈A,η*(z x)^2≤∑a,w (axes (.inr ⟨src x,a⟩))*(O x (axes (.inr ⟨src x,a⟩)))^2)
    (budget : (∑j : Fin t,∑k,w k*((if axes (.inl j)=k then 1 else 0)-
      ∑x : I,C (axes (.inl j)) x*O x k)^2)≤H) :
    ((t:ℝ)/128*η)*(((t:ℝ)-b)/2-h-H*L⁻¹)≤(7/2:ℝ)*H*(b+h+H*L⁻¹) := by
  classical
  obtain ⟨E,D,dis,cov,twice,obs,mem,uniq,out⟩ := split_group_observations A src
  have visits : 2*(E.card:ℝ)+D.card≤A.card := by exact_mod_cast twice
  have el : E.card≤t := by
    exact_mod_cast (show (E.card:ℝ)≤t by linarith only [visits,count,room,(Nat.cast_nonneg D.card : (0:ℝ)≤D.card)])
  obtain ⟨V,pv,kills,score⟩ := frame E D dis el
  let en (i : Fin D.card) := (D.equivFin.symm i).val
  let g : Fin D.card ↪ Fin (4*t) := D.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let modes := ((Function.Embedding.refl (Fin t)).sumMap (g.sigmaMap (fun _ => Function.Embedding.refl _))).trans axes
  let M := U.submatrix en id*V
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
  have rid := score L η H lp np (lower.trans budget)
  have vv : ((t-E.card:ℕ):ℝ)=(t:ℝ)-E.card := Nat.cast_sub el
  have upper : ((D.card-(t-E.card):ℕ):ℝ)≤b := by
    by_cases small : D.card≤t-E.card
    · simpa [Nat.sub_eq_zero_of_le small] using bn
    · rw [Nat.cast_sub (by omega),vv]
      linarith only [visits,count,(Nat.cast_nonneg E.card : (0:ℝ)≤E.card)]
  rw [vv] at rid
  apply (mul_le_mul_of_nonneg_left (show ((t:ℝ)-b)/2-h-H*L⁻¹≤(t:ℝ)-E.card-h-H*L⁻¹ by
    linarith only [visits,count,(Nat.cast_nonneg D.card : (0:ℝ)≤D.card)]) (by positivity : 0≤(t:ℝ)/128*η)).trans
  exact rid.trans (mul_le_mul_of_nonneg_left (by linarith only [upper]) (mul_nonneg (by norm_num) hn))

#print axioms observed_ridge_group_budget
end VolumePaper.MultiEnd

