import VolumePaper.FixedEndThinning
import VolumePaper.FixedEndGame
import VolumePaper.DesignRounding

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

private theorem supported_law {m r : ℕ} (W : RMat m r) (t : Fin m → ℝ)
    (ht : ∀ j,0≤t j) (hP : 0<∑ j,t j)
    (hi : ∀ a b, ∑ j,t j*(W j a*W j b)=if a=b then 1 else 0) :
    ∃ (s : ℕ) (e : Fin s ↪ Fin m) (p : Fin s → ℝ),
      s=(univ.filter (fun j => 0<t j)).card ∧
      Isotropic p (fun j a => Real.sqrt (∑ i,t i)*W (e j) a) := by
  let S := univ.filter (fun j => 0<t j)
  let e : Fin S.card ≃ S := Fintype.equivOfCardEq (by simp)
  let f : Fin S.card ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  let P := ∑ i,t i
  have sumSupport (a : Fin m → ℝ) : ∑ i,t (f i)*a (f i)=∑ i,t i*a i := by
    change (∑ i,t (e i).val*a (e i).val)=_
    rw [e.sum_comp (fun j : S => t j.val*a j.val),←Finset.sum_subtype S (by simp) (fun j => t j*a j)]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have he : t j=0 := le_antisymm (le_of_not_gt (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))) (ht j)
    rw [he,zero_mul]
  refine ⟨S.card,f,fun i => t (f i)/P,rfl,?_⟩
  constructor
  · exact fun i => div_pos (mem_filter.mp (e i).property).2 hP
  · have h := sumSupport (fun _ => 1)
    simp only [mul_one] at h
    rw [←sum_div,h,div_self hP.ne']
  · ext a b
    rw [Matrix.sum_apply]
    change (∑ i,t (f i)/P*((Real.sqrt P*W (f i) a)*(Real.sqrt P*W (f i) b)))=_
    have eq (i) : t (f i)/P*((Real.sqrt P*W (f i) a)*(Real.sqrt P*W (f i) b))=
        t (f i)*(W (f i) a*W (f i) b) := by
      rw [show (Real.sqrt P*W (f i) a)*(Real.sqrt P*W (f i) b)=
        (Real.sqrt P)^2*(W (f i) a*W (f i) b) by ring,Real.sq_sqrt hP.le]
      have Ppos : P≠0 := hP.ne'
      field_simp [Ppos]
      rfl
    simp_rw [eq]
    rw [sumSupport (fun j => W j a*W j b),hi,Matrix.one_apply]

/-- Both ordinary-law support reductions in Theorem 11.1. New laws have
strictly positive masses and are explicitly indexed by original labels.
The direct rows all contract by the same scalar; inverse rows are unchanged. -/
theorem bounded_isotropic_laws {m r : ℕ} (hr : 0<r) (p : Fin m → ℝ) (W : RMat m r)
    (hp : Isotropic p W) :
    (∃ (s : ℕ) (e : Fin s ↪ Fin m) (q : Fin s → ℝ) (P : ℝ), s≤(r+1).choose 2 ∧
      0<P ∧ P≤1 ∧ Isotropic q (fun j a => Real.sqrt P*W (e j) a)) ∧
    (∃ (s : ℕ) (e : Fin s ↪ Fin m) (q : Fin s → ℝ), s≤(r+1).choose 2+1 ∧
      Isotropic q (W.submatrix e id)) := by
  have hm a b : ∑ i,p i*(W i a*W i b)=if a=b then 1 else 0 := by
    have h := congrArg (fun M : Square r => M a b) hp.moment
    simpa only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,Matrix.one_apply] using h
  obtain ⟨⟨t,ht,hi,hP,hP1,hcard⟩,⟨u,hu,hui,h1,hucard⟩⟩ :=
    thin_isotropic_law hr W p (fun i => (hp.positive i).le) hp.mass hm
  obtain ⟨s,e,q,hs,hq⟩ := supported_law W t ht.1 hP hi
  obtain ⟨s',e',q',hs',hq'⟩ := supported_law W u hu.1 (by linarith) hui
  exact ⟨⟨s,e,q,_,hs ▸ hcard,hP,hP1,hq⟩,
    ⟨s',e',q',hs' ▸ hucard,by simpa only [h1,Real.sqrt_one,one_mul] using hq'⟩⟩

end
end VolumePaper.FixedEnd
