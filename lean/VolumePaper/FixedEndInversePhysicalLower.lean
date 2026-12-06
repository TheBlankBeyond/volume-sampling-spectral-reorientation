import VolumePaper.FixedEndInverseReserveCap
import VolumePaper.FixedEndInverseSortedProtection

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

theorem inverse_active_subspectrum {n N R r b : ℕ} (e : Fin N ⊕ Fin R ≃ Fin n)
    (rn : r≤N) (rb : r≤b) (bn : b≤n)
    (h : ∀ i : Fin N, (e (.inl i)).val=(if i.val<r then i.val else b+(i.val-r)))
    (v : Fin n→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v) :
    let w (i : Fin N) := v (e (.inl i))
    Antitone w ∧ massAfter w r≤massAfter v b ∧
    (∀ i : Fin N,r ≤ i.val → ∃ j : Fin n,b ≤ j.val ∧ w i=v j) ∧
    (∀ i : Fin r,w (Fin.castLEEmb rn i)=v ⟨i.val,by have := i.isLt; omega⟩) := by
  let w (i : Fin N) := v (e (.inl i))
  have monotone : Monotone (fun i : Fin N => e (.inl i)) := by
    intro i j le
    change i.val≤j.val at le
    change (e (.inl i)).val≤(e (.inl j)).val
    rw [h,h]
    split_ifs <;> omega
  have tails : ∀ i : Fin N,r ≤ i.val → b≤(e (.inl i)).val := by
    intro i hi; simp [h,not_lt.mpr hi]
  let F : Fin N ↪ Fin n := ⟨fun i => e (.inl i),fun _ _ eq => Sum.inl.inj (e.injective eq)⟩
  have sub : (univ.filter (fun i : Fin N => r ≤ i.val)).map F⊆
      univ.filter (fun j : Fin n => b ≤ j.val) := by
    intro j mem
    obtain ⟨i,hi,rfl⟩ := mem_map.mp mem
    simp only [mem_filter,mem_univ,true_and] at hi ⊢
    exact tails i hi
  refine ⟨ord.comp_monotone monotone,?_,fun i hi => ⟨e (.inl i),tails i hi,rfl⟩,?_⟩
  · unfold massAfter
    change (∑ i∈univ.filter (fun j : Fin N => r ≤ j.val),v (F i))≤_
    rw [←sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (vp i).le)
  · intro i
    apply congrArg v
    apply Fin.ext
    simp [h,show (Fin.castLEEmb rn i).val = i.val from rfl,i.isLt]

theorem inverse_real_active_comparison {n l N R r b h d a : ℕ}
    (hl : 0<l) (ln : l≤n) (hr : 0<r) (rh : r≤h)
    (rn : r≤N) (rb : r≤b) (bn : b≤n)
    (hp : 0<N) (rp : 0<R) (sum : N+R=n)
    (size : N=h*(d+1)) (dyadic : d+1=2^a)
    (bins : (r+1).choose 2+1<h)
    (e : Fin N ⊕ Fin R ≃ Fin n)
    (labels : ∀ i : Fin N, (e (.inl i)).val=(if i.val<r then i.val else b+(i.val-r)))
    (v : Fin n→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (s S η F A μ : ℝ) (Sp : 0≤S) (spos : 0<s) (ηp : 0≤η)
    (Fp : 0<F) (F1 : F<1) (Ap : 0≤A) (μp : 0<μ)
    (Mcap : massAfter v b≤S) (cap : ∀ i : Fin n,b ≤ i.val → v i≤A)
    (room : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))≤η)
    (diag : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))+(S+(h:ℝ)*A)≤s+η)
    (low : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))+(h:ℝ)*(⌈(30/F)^4⌉₊:ℝ)*A+F*(S+(h:ℝ)*A)≤η)
    (reserve : (n:ℝ)*((∑ j : Fin R,v (e (.inr j)))/(R:ℝ))≤s)
    (error : (((r+1).choose 2+1:ℕ):ℝ)/h*((r:ℝ)/s)≤μ)
    (error' : (l:ℝ)^2*η/s^2≤μ) :
    let head (i : Fin r) := v ⟨i.val,by have := i.isLt; omega⟩
    (N:ℝ)/(n:ℝ)*(inverseGame l s (diagonal (fun j => Real.sqrt (head j)))-3*μ)
        ≤ x (fun i => (v i)⁻¹) (n-l)/(n:ℝ) := by
  let w i := v (e (.inl i))
  let head (i : Fin r) := v ⟨i.val,by have := i.isLt; omega⟩
  let G := inverseGame l s (diagonal (fun j => Real.sqrt (head j)))
  obtain ⟨anti,mass,far,heads⟩ := inverse_active_subspectrum e rn rb bn labels v vp ord
  have small (i : Fin N) (hi : r ≤ i.val) : w i≤A := by
    obtain ⟨j,hj,e⟩ := far i hi
    exact e.trans_le (cap j hj)
  have goalcomp : G-μ < inverseGame l s (diagonal (fun j : Fin r => Real.sqrt (w (Fin.castLEEmb rn j)))) := by
    have ww : (fun j : Fin r => Real.sqrt (w (Fin.castLEEmb rn j)))=(fun j => Real.sqrt (head j)) := by
      funext j
      exact congrArg Real.sqrt (heads j)
    rw [ww]
    change G-μ<G
    linarith only [μp]
  obtain ⟨Q,hQ,t⟩ := inverse_sorted_active_protection hr rh rn size dyadic bins w (fun _ => vp _) anti
    S A s η F (mass.trans Mcap) small Sp Ap spos ηp Fp F1 room diag low (G-μ) goalcomp
  apply inverse_reserve_protection e sum ln hp rp v vp s spos reserve Q hQ (G-3*μ)
  intro J hJ
  exact (show G-3*μ≤_ from by linarith only [error,error']).trans (t J hJ)

#print axioms inverse_real_active_comparison
end
end VolumePaper.FixedEnd
