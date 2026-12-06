import VolumePaper.FixedEndPairFrameLeverages
import VolumePaper.PairEndPairCost

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePlanar
open scoped BigOperators Classical
noncomputable section

theorem chart_minor_scale {n : ℕ} (U : RMat n 2) (T : Square 2) (i j : Fin n) :
    minor ((U*T) · 0) ((U*T) · 1) i j=T.det^2*minor (U · 0) (U · 1) i j := by
  simp [minor,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- The normalized five-row chart can be proved in unwhitened
coordinates. All pair weights and row sums share exactly one scale. -/
theorem planar_frame_chart_upper {n : ℕ} (U : RMat n 2) (UP : Parseval U) (T : Square 2)
    (Tn : T.det≠0) (τ : ℝ) (τp : 0<τ) {i j : Fin n} (ne : i≠j)
    (rowPos : 0<(∑q,minor ((U*T) · 0) ((U*T) · 1) i q)+
      (∑q,minor ((U*T) · 0) ((U*T) · 1) j q))
    (chart : τ*((∑q,minor ((U*T) · 0) ((U*T) · 1) i q)+
      (∑q,minor ((U*T) · 0) ((U*T) · 1) j q))≤
      minor ((U*T) · 0) ((U*T) · 1) i j) :
    basisCost U≤τ⁻¹ := by
  let J : Finset (Fin n) := {i,j}
  let r := lev (U · 0) (U · 1)
  let w := minor (U · 0) (U · 1)
  have ca : 0<T.det^2 := sq_pos_of_ne_zero Tn
  have hu : VolumePlanar.inner (U · 0) (U · 0)=1 := by simpa using PairSharp.gram_entries UP 0 0
  have hv : VolumePlanar.inner (U · 1) (U · 1)=1 := by simpa using PairSharp.gram_entries UP 1 1
  have huv : VolumePlanar.inner (U · 0) (U · 1)=0 := by simpa using PairSharp.gram_entries UP 0 1
  have rows (q : Fin n) : (∑a,w q a)=r q := row_mass _ _ hu hv huv q
  simp_rw [chart_minor_scale,←mul_sum] at rowPos chart
  change 0<T.det^2*(∑ q,w i q)+T.det^2*(∑ q,w j q) at rowPos
  change τ*(T.det^2*(∑ q,w i q)+T.det^2*(∑ q,w j q))≤T.det^2*w i j at chart
  rw [rows,rows] at rowPos chart
  have rp : 0<r i+r j := by
    rw [←mul_add] at rowPos
    exact pos_of_mul_pos_right rowPos ca.le
  have W : τ*(r i+r j)≤w i j := by
    apply (mul_le_mul_iff_right₀ ca).mp
    nlinarith only [chart]
  have Wp : 0<w i j := (mul_pos τp rp).trans_le W
  have form : (gram U J)⁻¹.trace=(r i+r j)/(w i j) := by
    simpa [J,r,w,ridgeCost,PairSharp.rowCost] using PairSharp.ridge_pair U i j ne (0:ℝ)
  have det : (gram U J).det≠0 := by
    intro h
    have z : (gram U J)⁻¹=0 := by simp [Matrix.inv_def,h]
    rw [z,Matrix.trace_zero] at form
    exact (div_pos rp Wp).ne form
  refine (basisCost_le_of_basis U J (by simp [J,ne]) det).trans ?_
  rw [form,←one_div]
  exact (le_div_iff₀ τp).mpr (by
    calc
      (r i+r j)/w i j*τ=(τ*(r i+r j))/w i j := by ring
      _ ≤ 1 := (div_le_iff₀ Wp).mpr (by simpa using W))

#print axioms planar_frame_chart_upper

/-- Right normalization by two rows with maximum absolute determinant.
The chart retains all five rows and imposes the true maximal-minor
constraints, including on the pairs not containing either anchor. -/
theorem maximal_minor_chart {n : ℕ} (U : RMat n 2) (UP : Parseval U) :
    ∃ (T : Square 2) (i j : Fin n), T.det≠0 ∧ i≠j ∧
      (U*T) i 0=1 ∧ (U*T) i 1=0 ∧
      (U*T) j 0=0 ∧ (U*T) j 1=1 ∧
      (∀ a b,minor ((U*T) · 0) ((U*T) · 1) a b≤1) ∧
      (∀ a c,|(U*T) a c|≤1) := by
  let w a b := minor (U · 0) (U · 1) a b
  have hu : VolumePlanar.inner (U · 0) (U · 0)=1 := by simpa using PairSharp.gram_entries UP 0 0
  have hv : VolumePlanar.inner (U · 1) (U · 1)=1 := by simpa using PairSharp.gram_entries UP 1 1
  have huv : VolumePlanar.inner (U · 0) (U · 1)=0 := by simpa using PairSharp.gram_entries UP 0 1
  have exi : ∃ i, U i 0≠0 := by
    by_contra! h
    simp [VolumePlanar.inner,h] at hu
  obtain ⟨k,hk⟩ := exi
  have exj : ∃ j, 0<w k j := by
    by_contra! h
    have le : (∑j,w k j)≤0 := sum_nonpos (fun j _ => h j)
    have eq := row_mass (U · 0) (U · 1) hu hv huv k
    dsimp [w] at le
    rw [eq] at le
    exact (not_le_of_gt (show 0<lev (U · 0) (U · 1) k from
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg _))) le
  obtain ⟨l,hl⟩ := exj
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => w p.1 p.2) ⟨(k,l),mem_univ _⟩
  rcases a with ⟨i,j⟩
  have pos : 0<w i j := hl.trans_le (ha (k,l) (mem_univ _))
  have ij : i≠j := by
    rintro rfl
    simpa [w,minor,mul_comm] using pos
  let s : Fin 2 → Fin n := ![i,j]
  let P : Square 2 := U.submatrix s id
  have Pd : P.det^2=w i j := by
    simp [P,s,w,minor,Matrix.det_fin_two]
  have pn : P.det≠0 := by
    intro zero
    simp [zero] at Pd
    exact pos.ne' Pd.symm
  let T := P⁻¹
  have Pdunit : IsUnit P.det := isUnit_iff_ne_zero.mpr pn
  have Pid : P*T=1 := Matrix.mul_nonsing_inv P Pdunit
  have detmul : P.det*T.det=1 := by
    rw [←Matrix.det_mul,Pid,Matrix.det_one]
  have Tn : T.det≠0 := by
    intro zero
    simp [zero] at detmul
  let V := U*T
  have ids (a b : Fin 2) : V (s a) b=(1:Square 2) a b := by
    change (P*T) a b = _
    rw [Pid]
  have i0 : V i 0=1 := by simpa [s] using ids 0 0
  have i1 : V i 1=0 := by simpa [s] using ids 0 1
  have j0 : V j 0=0 := by simpa [s] using ids 1 0
  have j1 : V j 1=1 := by simpa [s] using ids 1 1
  have bound (a b : Fin n) : minor (V · 0) (V · 1) a b≤1 := by
    rw [show V=U*T from rfl,chart_minor_scale]
    change T.det^2*w a b≤1
    calc
      _ ≤ T.det^2*w i j := mul_le_mul_of_nonneg_left (ha (a,b) (mem_univ _)) (sq_nonneg _)
      _ = 1 := by rw [←Pd,←mul_pow,mul_comm T.det,detmul,one_pow]
  refine ⟨T,i,j,Tn,ij,i0,i1,j0,j1,bound,?_⟩
  intro a c
  fin_cases c
  · have q := bound a j
    simp [minor,j0,j1] at q
    exact q
  · have q := bound i a
    simp [minor,i0,i1] at q
    exact q

#print axioms maximal_minor_chart
end
end VolumePaper.PairEnd
