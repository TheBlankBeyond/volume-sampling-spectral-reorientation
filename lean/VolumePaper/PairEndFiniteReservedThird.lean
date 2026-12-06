import VolumePaper.PairEndFinitePhysicalSaving

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse VolumePaper.Model
noncomputable section

theorem finite_two_reserved_third {n : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (s : Finset (Fin n)) (i j : Fin n) (hi : i∈s) (hj : j∈s.erase i)
    (mass : ∑a∈s,v a=1) (N : ℝ) (N2 : 2≤N) (sz : (((s.erase i).erase j).card:ℝ)≤N) :
    espOn v s 3≤finiteV N (v i) (v j) := by
  let r := s.erase i
  let q := r.erase j
  let R := ∑a∈q,v a
  have Rp : 0≤R := sum_nonneg (fun i _ => (vp i).le)
  have np : 0<N := by linarith only [N2]
  have cut (S : Finset (Fin n)) (i : Fin n) (hi : i∈S) (k : ℕ) :
      espOn v S (k+1)=espOn v (S.erase i) (k+1)+v i*espOn v (S.erase i) k := by
    simpa only [insert_erase hi] using esp_insert v (notMem_erase i S) k
  have h0 := cut s i hi
  have h1 := cut r j hj
  have sum (S : Finset (Fin n)) : espOn v S 1=∑a∈S,v a := by simp [espOn,powersetCard_one]
  have zero (S : Finset (Fin n)) : espOn v S 0=1 := by simp [espOn]
  have er : espOn v r 1=v j+R := by rw [h1 0,sum,zero];dsimp [R,q];ring
  have unit : v i+v j+R=1 := by
    have m := h0 0
    change espOn v s 1=espOn v r 1+v i*espOn v r 0 at m
    rw [sum,mass,er,zero] at m
    linarith only [m]
  have e : espOn v s 3=v i*v j*R+(v i+v j)*espOn v q 2+espOn v q 3 := by
    rw [h0 2]
    change espOn v r 3+v i*espOn v r 2=_
    rw [h1 2,h1 1,sum]
    dsimp [q,R];ring
  obtain ⟨s2,s3⟩ := finite_counts_padded v (fun i => (vp i).le) q N sz
  let U := (N-1)*R^2/(2*N)
  have ub : espOn v q 2≤U := (le_div_iff₀ (by positivity)).mpr (by linarith only [s2])
  have coeff : 0≤(N-2)*R := mul_nonneg (sub_nonneg.mpr N2) Rp
  have tb : espOn v q 3≤(N-2)*R/(3*N)*U := by
    apply (mul_le_mul_iff_right₀ (show 0<3*N by positivity)).mp
    have nc : 3*N≠0 := by positivity
    rw [show 3*N*((N-2)*R/(3*N)*U)=(N-2)*R*U by field_simp]
    exact s3.trans (mul_le_mul_of_nonneg_left ub coeff)
  rw [e,finiteV,show 1-v i-v j=R by linarith only [unit]]
  apply (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ub (add_nonneg (vp i).le (vp j).le))) tb).trans_eq
  dsimp only [U];field_simp [np.ne'];ring

end
end VolumePaper.PairEnd

