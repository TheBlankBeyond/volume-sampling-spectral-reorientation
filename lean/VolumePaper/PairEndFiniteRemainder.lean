import VolumePaper.PairEndDirectRelative

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse
open scoped BigOperators
noncomputable section

/-- The finite-cardinality version of the third elementary-symmetric count.
The residual is half the sum of squared pair differences times the mass
outside that pair. -/
theorem finite_third_count {n : ℕ} (w : Fin n → ℝ)
    (wp : ∀i,0≤w i) (s : Finset (Fin n)) :
    3*(s.card:ℝ)*espOn w s 3≤((s.card:ℝ)-2)*(∑i∈s,w i)*espOn w s 2 := by
  classical
  let N : ℝ := s.card
  let P := ∑i∈s,w i
  let Q := ∑i∈s,(w i)^2
  let T := ∑i∈s,(w i)^3
  let F := fun i j => (w i-w j)^2*(P-w i-w j)
  have nonneg : 0≤∑i∈s,∑j∈s,F i j := by
    refine sum_nonneg (fun i hi => sum_nonneg (fun j hj => ?_))
    by_cases eq : i=j
    · simp [F,eq]
    have js := mem_erase.mpr ⟨Ne.symm eq,hj⟩
    have rest := single_le_sum (s:=s.erase i) (f:=w) (fun k _ => wp k) js
    have mass := add_sum_erase s w hi
    exact mul_nonneg (sq_nonneg _) (by dsimp only [P];linarith only [rest,mass])
  have row (i) : ∑j∈s,F i j =
      N*(P*(w i)^2-(w i)^3)+P*Q-2*P*w i*P-T+(w i)^2*P+w i*Q := by
    have point j : F i j = (P*(w i)^2-(w i)^3)+P*(w j)^2-2*P*w i*w j-(w j)^3+
        (w i)^2*w j+w i*(w j)^2 := by dsimp [F];ring
    simp only [point,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    rw [mul_sub]
  have sum : (∑i∈s,∑j∈s,F i j)=2*((N+1)*P*Q-P^3-N*T) := by
    simp_rw [row]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul]
    change N*(P*Q-T)+N*(P*Q)-(2*P*P)*P-N*T+Q*P+P*Q=_
    ring
  rw [sum] at nonneg
  have e₂ := esp_two_moment w s
  have e₃ := third_symmetric_moment w s
  change 2*espOn w s 2=P^2-Q at e₂
  change 6*espOn w s 3=P^3-3*P*Q+2*T at e₃
  change 3*N*espOn w s 3≤(N-2)*P*espOn w s 2
  nlinarith only [nonneg,congrArg (fun z => (N-2)*P*z) e₂,congrArg (fun z => N*z) e₃]

theorem finite_second_count {n : ℕ} (w : Fin n→ℝ) (s : Finset (Fin n)) :
    2*(s.card:ℝ)*espOn w s 2≤((s.card:ℝ)-1)*(∑i∈s,w i)^2 := by
  let N : ℝ := s.card
  let P := ∑i∈s,w i
  let Q := ∑i∈s,(w i)^2
  have row (i) : (∑j∈s,(w i-w j)^2)=N*(w i)^2-2*w i*P+Q := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    rfl
  have bound : 0≤∑i∈s,∑j∈s,(w i-w j)^2 :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  simp_rw [row] at bound
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] at bound
  change 0≤N*Q-2*P*P+N*Q at bound
  have square := esp_two_moment w s
  change 2*espOn w s 2=P^2-Q at square
  change 2*N*espOn w s 2≤(N-1)*P^2
  nlinarith only [bound,congrArg (fun z => N*z) square]

/-- Scalar padding by zero weights enlarges the admissible cardinality in
    both moment estimates. This operation uses only elementary polynomials. -/
theorem finite_counts_padded {n : ℕ} (w : Fin n→ℝ) (wp : ∀i,0≤w i)
    (s : Finset (Fin n)) (N : ℝ) (size : (s.card:ℝ)≤N) :
    let R := ∑i∈s,w i
    let u := espOn w s 2
    let t := espOn w s 3
    2*N*u≤(N-1)*R^2 ∧ 3*N*t≤(N-2)*R*u := by
  let R := ∑i∈s,w i
  let u := espOn w s 2
  let t := espOn w s 3
  let D : ℝ := s.card
  have sharp₂ := finite_second_count w s
  have sharp₃ := finite_third_count w wp s
  have free₂ := esp_count w wp s 1
  have free₃ := esp_count w wp s 2
  have sum1 : espOn w s 1=R := by simp [espOn,R,powersetCard_one]
  rw [sum1] at free₂
  norm_num at free₂ free₃
  change 2*u≤R*R at free₂
  change 3*t≤R*u at free₃
  change 2*D*u≤(D-1)*R^2 at sharp₂
  change 3*D*t≤(D-2)*R*u at sharp₃
  change 2*N*u≤(N-1)*R^2 ∧ 3*N*t≤(N-2)*R*u
  have diff : 0≤N-D := sub_nonneg.mpr size
  exact ⟨by nlinarith only [sharp₂,mul_nonneg diff (sub_nonneg.mpr free₂)],
    by nlinarith only [sharp₃,mul_nonneg diff (sub_nonneg.mpr free₃)]⟩

/-- Replace the residual spectrum by equal entries in a quotient with four
    fixed head atoms. The finite quadratic and cubic contributions are
    correlated through the dimension-sensitive elementary-symmetric count. -/
theorem flat_remainder_fraction (N R c d e u t q : ℝ) (N1 : 1≤N)
    (Rp : 0≤R) (cp : 0≤c) (dp : 0<d) (order : R≤N*c)
    (up : 0≤u) (uCap : 2*N*u≤(N-1)*R^2) (tCap : 3*N*t≤(N-2)*R*u)
    (qCap : 3*q≤c+R) (trueRatio : q*(d+c*R+u)=e+d*R+c*u+t) :
    let U := (N-1)*R^2/(2*N)
    let slope := (N-2)*R/(3*N)
    q≤(e+d*R+c*U+slope*U)/(d+c*R+U) := by
  let U := (N-1)*R^2/(2*N)
  let slope := (N-2)*R/(3*N)
  have np : 0<N := by linarith only [N1]
  have uU : u≤U := (le_div_iff₀ (by positivity)).mpr (by linarith only [uCap,mul_comm u (2*N)])
  have ts : t≤slope*u := by
    dsimp [slope]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [tCap]
  have qq : q≤c+slope := by
    dsimp [slope]
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right qCap np.le,order]
  have rem := mul_le_mul_of_nonneg_right qq (sub_nonneg.mpr uU)
  have U0 : 0≤U := up.trans uU
  change q≤(e+d*R+c*U+slope*U)/(d+c*R+U)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [ts,rem,trueRatio]

end
end VolumePaper.PairEnd
