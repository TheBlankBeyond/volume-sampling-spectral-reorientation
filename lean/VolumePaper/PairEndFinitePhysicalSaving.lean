import VolumePaper.PairEndFiniteNormalizedMean
import VolumePaper.PairEndFiniteHeadSaving

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse VolumePaper.Model
noncomputable section

/-- Finite tail moment with the two leading atoms fixed and all other atoms
    optimized subject to their mass and cardinality. -/
theorem finite_two_reserved_moment {n : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (s : Finset (Fin n)) (i j : Fin n) (hi : i∈s) (hj : j∈s.erase i)
    (mass : ∑a∈s,v a=1) (N : ℝ) (np : 0<N) (sz : (((s.erase i).erase j).card:ℝ)≤N) :
    espOn v s 2≤finiteU N (v i) (v j) := by
  let r := s.erase i
  let q := r.erase j
  let R := ∑a∈q,v a
  have cut (S : Finset (Fin n)) (i : Fin n) (hi : i∈S) (k : ℕ) :
      espOn v S (k+1)=espOn v (S.erase i) (k+1)+v i*espOn v (S.erase i) k := by
    simpa only [insert_erase hi] using esp_insert v (notMem_erase i S) k
  have h0 := cut s i hi
  have h1 := cut r j hj
  have sum (S : Finset (Fin n)) : espOn v S 1=∑a∈S,v a := by simp [espOn,powersetCard_one]
  have zero (S : Finset (Fin n)) : espOn v S 0=1 := by simp [espOn]
  have er : espOn v r 1=v j+R := by rw [h1 0,sum,zero]; dsimp [R,q]; ring
  have unit : v i+v j+R=1 := by
    have m := h0 0
    change espOn v s 1=espOn v r 1+v i*espOn v r 0 at m
    rw [sum,mass,er,zero] at m
    linarith only [m]
  have e : espOn v s 2=espOn v q 2+(v i+v j)*R+v i*v j := by
    change espOn v s (1+1)=_
    rw [h0 1]
    change espOn v r 2+v i*espOn v r 1=_
    rw [er,h1 1,sum]
    dsimp [q,R];ring
  have cap := (finite_counts_padded v (fun j => (vp j).le) q N sz).1
  change 2*N*espOn v q 2≤(N-1)*R^2 at cap
  rw [e,finiteU,show 1-v i-v j=R by linarith only [unit]]
  apply (mul_le_mul_iff_right₀ np).mp
  field_simp [np.ne']
  nlinarith only [cap,congrArg (fun x:ℝ => N*x^2) unit]

theorem finite_physical_mean_saving {n : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (i j : Fin n) (ne : i≠j) (mass : ∑k∈(univ.erase i).erase j,v k=1)
    (R U : ℝ) (Rp : 0<R) (b : R≤v j) (ord : v j≤v i)
    (uU : espOn v ((univ.erase i).erase j) 2≤U) (uHalf : U<1/2) :
    3*(1+v j/v i)*(1-U)/(1+2/R+1/(2*R^2))<v j*(3-y v 2) := by
  let r := univ.erase i
  let s := r.erase j
  let a := v i
  let b' := v j
  let u := espOn v s 2
  let t := espOn v s 3
  have u0 : 0≤u := sum_nonneg (fun _ _ => prod_nonneg (fun q _ => (vp q).le))
  have one : espOn v s 1=1 := by simpa [espOn,powersetCard_one] using mass
  have tu : t≤u := by
    have e := esp_count v (fun i => (vp i).le) s 2
    norm_num at e
    change 3*t≤(∑ x∈s,v x)*u at e
    rw [mass,one_mul] at e
    linarith only [e,u0]
  have hj : j∈r := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have split (k : ℕ) : espOn v r (k+1)=espOn v s (k+1)+b'*espOn v s k := by
    simpa only [insert_erase hj] using esp_insert v (notMem_erase j r) k
  have outer (k : ℕ) : elementary v (k+1)=espOn v r (k+1)+a*espOn v r k := by
    simpa only [insert_erase (mem_univ i)] using esp_insert v (notMem_erase i univ) k
  have f1 : espOn v r 1=b'+1 := by rw [split 0,one,show espOn v s 0=1 by simp [espOn]]; ring
  have f2 : espOn v r 2=b'+u := by rw [split 1,one]; dsimp [u]; ring
  have f3 : espOn v r 3=b'*u+t := by rw [split 2]; dsimp [u,t]; ring
  have e2 : elementary v 2=(b'+1)*a+(b'+u) := by rw [outer 1,f2,f1]; ring
  have e3 : elementary v 3=(b'+u)*a+(b'*u+t) := by rw [outer 2,f3,f2]; ring
  have yh : y v 2=3*((b'+u)*a+(b'*u+t))/((b'+1)*a+(b'+u)) := by
    rw [y,e2,e3]
    norm_num
  rw [yh]
  exact finite_head_mean_saving a b' R u t U Rp b ord u0 uU (uU.trans_lt uHalf)
    (by linarith only [uHalf]) tu

end
end VolumePaper.PairEnd

