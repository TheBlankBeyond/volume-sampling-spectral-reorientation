import VolumePaper.FixedEndPlanarOpt

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

theorem planar_inverse_score (M : Square 2) : M⁻¹.trace=M.trace/M.det := by
  rw [Matrix.inv_def,trace_smul,Matrix.adjugate_fin_two,trace_fin_two,trace_fin_two]
  simp [div_eq_mul_inv,mul_comm,add_comm]

private theorem mixed_weighted {m : ℕ} (A : Square 2) (W : RMat m 2) (w : Fin m → ℝ) :
    ∑ j,w j*planarMixed A (vecMulVec (W j) (W j))=planarMixed A (planarMoment W w) := by
  simp only [planarMixed,planarMoment,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum,sum_mul,vecMulVec_apply]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- A three-label unbiased rounding changes the expected two-dimensional
determinant by exactly the determinant of the random extra atom's mean
covariance (times the squared sign). -/
theorem planar_rounding_determinant {m : ℕ} (W : RMat m 2) (w : Fin m → ℝ)
    (hw : ∑ j,w j=1) (T : Square 2) (s : ℝ) :
    (∑ j,w j*(T+s • vecMulVec (W j) (W j)).det)=
      (T+s • planarMoment W w).det-s^2*(planarMoment W w).det := by
  simp only [det_planar_affine,det_planar_rank_one,mul_zero,add_zero]
  simp only [mul_add,sum_add_distrib,←sum_mul,hw,one_mul]
  rw [show (∑ j, w j*(s*planarMixed T (vecMulVec (W j) (W j))))=
    s*(∑ j,w j*planarMixed T (vecMulVec (W j) (W j))) by rw [mul_sum]; apply sum_congr rfl; intros; ring,
    mixed_weighted]
  ring

/-- From a determinant-maximizing covariance, any unbiased rounding that
differs by at most one randomized atom supplies a nonsingular planar design
of cost at most 2k/(k²−1). This includes atoms equal to zero. -/
theorem planar_rounding_select {m : ℕ} {k : ℕ} (hk : 2≤k) (W : RMat m 2)
    (q w : Fin m → ℝ) (hw : ∀ j,0≤w j) (wm : ∑ j,w j=1)
    (s : ℝ) (hs : s^2≤1) (h : Fin m → Fin m → ℕ)
    (hrows : ∀ i j, (h j i:ℝ)=(k:ℝ)*q i+s*((if i=j then 1 else 0)-w i))
    (hJ : (planarMoment W q).PosDef)
    (hbest : (planarMoment W w).det≤(planarMoment W q).det)
    (htrace : (planarMoment W q).trace≤2*(planarMoment W q).det) :
    ∃ j, let M := planarMoment W (fun i => (h j i:ℝ))
      M.PosDef ∧ M⁻¹.trace≤2*(k:ℝ)/((k:ℝ)^2-1) := by
  let J := planarMoment W q
  let B := planarMoment W w
  let Q (j) := planarMoment W (fun i => (h j i:ℝ))
  let T := (k:ℝ) • J-s • B
  have shape (j) : Q j=T+s • vecMulVec (W j) (W j) := by
    ext a b
    simp only [Q,T,J,B,planarMoment,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.sum_apply,vecMulVec_apply,hrows]
    simp only [add_mul,sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum]
    have ex : (∑ i, s*(if i=j then 1 else 0)*(W i a*W i b))=s*(W j a*W j b) := by
      simp [mul_ite,ite_mul]
    rw [ex]
    ring_nf
  have av : T+s • B=(k:ℝ) • J := sub_add_cancel _ _
  have tr (j) := congrArg Matrix.trace (shape j)
  have Etr : (∑ j,w j*(Q j).trace)=(k:ℝ)*J.trace := by
    simp_rw [tr,trace_add,trace_smul,smul_eq_mul,mul_add,sum_add_distrib,←sum_mul,wm,one_mul]
    have e : (∑ j,w j*(s*(vecMulVec (W j) (W j)).trace))=s*B.trace := by
      simp only [B,planarMoment,Matrix.trace_sum,trace_smul,smul_eq_mul,mul_sum]
      apply sum_congr rfl; intros; ring
    rw [e,← smul_eq_mul,←trace_smul,←trace_add,av,trace_smul,smul_eq_mul]
  have Edet : (∑ j,w j*(Q j).det)=(k:ℝ)^2*J.det-s^2*B.det := by
    simp_rw [shape]
    rw [planar_rounding_determinant W w wm,show planarMoment W w=B from rfl,av,det_smul]
    simp
  have bpos : 0≤B.det := (planarMoment_pos W w hw).det_nonneg
  have gap := (mul_le_of_le_one_left bpos hs).trans hbest
  have kp : (2:ℝ)≤k := by exact_mod_cast hk
  have k2 : 0<(k:ℝ)^2-1 := by nlinarith [sq_nonneg ((k:ℝ)-2)]
  have kp' : 0<(k:ℝ) := by linarith
  let F j := 2*(k:ℝ)*(Q j).det-((k:ℝ)^2-1)*(Q j).trace
  have ef : (∑ j,w j*F j)=2*(k:ℝ)*(∑ j,w j*(Q j).det)-((k:ℝ)^2-1)*(∑ j,w j*(Q j).trace) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro j _; dsimp [F]; ring
  have nonneg : 0≤∑ j,w j*F j := by
    rw [ef,Edet,Etr]
    nlinarith only [mul_nonneg (mul_nonneg kp'.le k2.le) (sub_nonneg.mpr htrace),
      mul_nonneg kp'.le (sub_nonneg.mpr gap)]
  have psd j : (Q j).PosSemidef := planarMoment_pos W _ (fun _ => Nat.cast_nonneg _)
  obtain ⟨j,hj,hhj⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun j _ => mul_nonneg (hw j) (psd j).trace_nonneg)).mp
    (Etr ▸ mul_pos kp' hJ.trace_pos : 0<∑ j,w j*(Q j).trace)
  have wpos : 0<w j := (mul_pos_iff.mp hhj).resolve_right (fun h => h.1.not_ge (hw j)) |>.1
  have tpos : 0<(Q j).trace := (mul_pos_iff.mp hhj).resolve_right (fun h => h.1.not_ge (hw j)) |>.2
  by_contra! fail
  have fneg (z) (hp : 0<(Q z).trace) : F z<0 := by
    by_cases det0 : (Q z).det=0
    · dsimp [F]; rw [det0,mul_zero,zero_sub]; exact neg_lt_zero.mpr (mul_pos k2 hp)
    have pd := (psd z).posDef_iff_det_ne_zero.mpr det0
    have bad : 2*(k:ℝ)/((k:ℝ)^2-1)<(Q z)⁻¹.trace :=
      lt_of_not_ge (fun le => fail z ⟨pd,le⟩)
    rw [planar_inverse_score,div_lt_div_iff₀ k2 pd.det_pos] at bad
    dsimp [F]; linarith
  have fle (z) : F z≤0 := by
    by_cases t : 0<(Q z).trace
    · exact (fneg z t).le
    have hz : Q z=0 := (psd z).trace_eq_zero_iff.mp (le_antisymm (le_of_not_gt t) (psd z).trace_nonneg)
    simp [F,hz,det_fin_two]
  have hsum := sum_lt_sum (s := univ) (fun z _ => mul_nonpos_of_nonneg_of_nonpos (hw z) (fle z))
    ⟨j,hj,mul_neg_of_pos_of_neg wpos (fneg j tpos)⟩
  simpa using (nonneg.not_gt (by simpa using hsum))

end
end VolumePaper.FixedEnd
