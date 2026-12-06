import VolumePaper.ExactDesignGeometry
import VolumePaper.PairSharp

namespace VolumePaper.PlanarSpikeEnd
open Matrix Finset
open scoped BigOperators Matrix
noncomputable section

def info (k x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k+x, y; y, k-x]

theorem info_det (k x y : ℝ) : (info k x y).det = k^2-x^2-y^2 := by
  rw [info,det_fin_two_of]
  ring

theorem info_cost (k x y : ℝ) : (info k x y)⁻¹.trace = (2*k)/(k^2-x^2-y^2) := by
  rw [Matrix.inv_def, trace_smul, Matrix.adjugate_fin_two, trace_fin_two_of,info_det]
  simp [info,smul_eq_mul,div_eq_mul_inv]
  ring

private def weights (k : ℝ) : Fin 3 → ℝ := Fin.cases (1/(k+1)) (fun _ => k/(2*(k+1)))

private def evenRows (k : ℝ) : Fin 3 → Fin 2 → ℝ :=
  Fin.cases ![Real.sqrt 2, 0] (Fin.cases ![Real.sqrt (1-1/k), Real.sqrt (1+1/k)]
    (fun _ => ![Real.sqrt (1-1/k), -Real.sqrt (1+1/k)]))

private def outer (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => w i*w j

private theorem evenRows_forms (k : ℝ) (hk : 1≤k) :
    outer (evenRows k 0) = info 1 1 0 ∧
    outer (evenRows k 1) = info 1 (-1/k) (Real.sqrt (1-1/k)*Real.sqrt (1+1/k)) ∧
    outer (evenRows k 2) = info 1 (-1/k) (-Real.sqrt (1-1/k)*Real.sqrt (1+1/k)) := by
  have hkl : (0:ℝ)<k := by linarith
  have hm : 0 ≤ 1-1/k := sub_nonneg.mpr ((div_le_iff₀ hkl).mpr (by simpa using hk))
  have hp : 0 ≤ 1+1/k := by positivity
  have h0 : Real.sqrt 2^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h1 := Real.mul_self_sqrt hm
  have h2 := Real.mul_self_sqrt hp
  have h1' := Real.mul_self_sqrt (show 0 ≤ 1-k⁻¹ by simpa using hm)
  have h2' := Real.mul_self_sqrt (show 0 ≤ 1+k⁻¹ by simpa using hp)
  have r1 : evenRows k 1 = ![Real.sqrt (1-1/k), Real.sqrt (1+1/k)] := rfl
  have r2 : evenRows k 2 = ![Real.sqrt (1-1/k), -Real.sqrt (1+1/k)] := rfl
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [outer,evenRows,info] <;> nlinarith only [h0]
  constructor
  · rw [r1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [outer,info] <;> (try simp [div_eq_mul_inv,h1',h2']) <;> ring
  rw [r2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outer,info] <;> (try simp [div_eq_mul_inv,h1',h2']) <;> ring

/-- The even-count isotropic law on three actual planar directions. Every
invertible information matrix made from its repeated observations has the
claimed lower cost, and a particular tuple attains it. -/
theorem even_planar_lower {m : ℕ} (hm : 0<m) :
    let k := 2*(m:ℝ)
    ∃ (w : Fin 3 → ℝ) (v : Fin 3 → Fin 2 → ℝ),
      (∀ i, 0<w i) ∧ (∑ i, w i)=1 ∧ (∑ i, w i • outer (v i))=1 ∧
      (∀ h : Fin 3 → ℕ, (∑ i, h i)=2*m →
        let Q := ∑ i, (h i:ℝ) • outer (v i)
        0 < Q.det → 2*k/(k^2-1) ≤ Q⁻¹.trace) ∧
      ∃ h : Fin 3 → ℕ, (∑ i,h i)=2*m ∧
        let Q := ∑ i, (h i:ℝ) • outer (v i)
        0 < Q.det ∧ Q⁻¹.trace = 2*k/(k^2-1) := by
  let k := 2*(m:ℝ)
  have hk : 2≤k := by
    have h : (1:ℝ)≤m := by exact_mod_cast hm
    dsimp [k]
    linarith
  have hkp : 0<k := by linarith
  let T := Real.sqrt (1-1/k)*Real.sqrt (1+1/k)
  have h0 : 0 ≤ 1-1/k := sub_nonneg.mpr ((div_le_iff₀ hkp).mpr (by linarith))
  have h1 : 0 ≤ 1+1/k := by positivity
  have hT : T^2=1-(1/k)^2 := by dsimp [T]; rw [mul_pow,Real.sq_sqrt h0,Real.sq_sqrt h1]; ring
  obtain ⟨a,b,c⟩ := evenRows_forms k (by linarith)
  change outer (evenRows k 1) = info 1 (-1/k) T at b
  have c' : outer (evenRows k 2) = info 1 (-1/k) (-T) := by simpa only [T,neg_mul] using c
  have sums (j : Fin 3 → ℝ) :
      (∑ i, j i • outer (evenRows k i)) =
        info (j 0+j 1+j 2) (j 0-(j 1+j 2)/k) ((j 1-j 2)*T) := by
    rw [Fin.sum_univ_three,a,b,c']
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [info,smul_eq_mul] <;> ring
  have kp : k+1≠0 := by positivity
  have raw (h : Fin 3 → ℕ) (hs : ∑ i, h i=2*m) :
      (∑ i, (h i:ℝ) • outer (evenRows k i)) =
        info k ((1+1/k)*(h 0:ℝ)-1) (((h 1:ℝ)-(h 2:ℝ))*T) := by
    have H : (h 0:ℝ)+(h 1:ℝ)+(h 2:ℝ)=k := by
      rw [Fin.sum_univ_three] at hs
      dsimp [k]
      exact_mod_cast hs
    rw [sums,H]
    congr 1
    field_simp [hkp.ne']
    linarith only [H]
  refine ⟨weights k,evenRows k,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change 0<1/(k+1)
      positivity
    · change 0<k/(2*(k+1))
      positivity
    · change 0<k/(2*(k+1))
      positivity
  · rw [Fin.sum_univ_three]
    change 1/(k+1)+k/(2*(k+1))+k/(2*(k+1))=1
    field_simp [kp]
    <;> ring
  · rw [sums]
    have hx : weights k 0-(weights k 1+weights k 2)/k=0 := by
      change 1/(k+1)-(k/(2*(k+1))+k/(2*(k+1)))/k=0
      field_simp [hkp.ne',kp]
      ring
    have hc : weights k 0+weights k 1+weights k 2=1 := by
      change 1/(k+1)+k/(2*(k+1))+k/(2*(k+1))=1
      field_simp [kp]
      <;> ring
    rw [hc,hx,show (weights k 1-weights k 2)*T=0 by
      change (k/(2*(k+1))-k/(2*(k+1)))*T=0
      rw [sub_self,zero_mul]]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [info,Matrix.one_apply]
  · intro h hs
    dsimp only
    rw [raw h hs,info_det,info_cost]
    intro hD
    have H := VolumePlanarDesign.even_witness m (h 0) (h 1) (h 2) hm
      (by simpa only [Fin.sum_univ_three] using hs)
    change 1 ≤ ((1+1/k)*(h 0:ℝ)-1)^2+(1-(1/k)^2)*((h 1:ℝ)-(h 2:ℝ))^2 at H
    simp only [mul_pow,hT] at hD ⊢
    exact div_le_div_of_nonneg_left (by positivity) hD (by linarith only [H])
  · let h : Fin 3 → ℕ := Fin.cases 0 (fun _ => m)
    have hs : ∑ i, h i=2*m := by
      rw [Fin.sum_univ_three]
      change 0+m+m=2*m
      omega
    refine ⟨h,hs,?_⟩
    dsimp only
    rw [raw h hs]
    have E : info k ((1+1/k)*(h 0:ℝ)-1) (((h 1:ℝ)-(h 2:ℝ))*T) = info k (-1) 0 :=
      by
        change info k ((1+1/k)*((0:ℕ):ℝ)-1) (((m:ℝ)-(m:ℝ))*T) = info k (-1) 0
        simp
    rw [E,info_det,info_cost]
    constructor
    · simp only [neg_sq,one_pow,zero_pow (by decide : 2 ≠ 0),sub_zero]
      nlinarith only [hk,sq_nonneg (k-2)]
    · norm_num [k]

#print axioms even_planar_lower

private def oddRows : Fin 2 → Fin 2 → ℝ :=
  Fin.cases ![Real.sqrt 2,0] (fun _ => ![0,Real.sqrt 2])

private theorem oddRow0 : outer (oddRows 0) = info 1 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [oddRows,outer,info]

private theorem oddRow1 : outer (oddRows 1) = info 1 (-1) 0 := by
  have e : oddRows 1=![0,Real.sqrt 2] := rfl
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [outer,info]

/-- In odd sample size the two orthogonal directions give the matching
isotropic design lower bound, with exact attainment. -/
theorem odd_planar_lower {m : ℕ} (hm : 0<m) :
    let k := 2*(m:ℝ)+1
    ∃ (w : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0<w i) ∧ (∑ i, w i)=1 ∧ (∑ i, w i • outer (v i))=1 ∧
      (∀ h : Fin 2 → ℕ, (∑ i, h i)=2*m+1 →
        let Q := ∑ i, (h i:ℝ) • outer (v i)
        0 < Q.det → 2*k/(k^2-1) ≤ Q⁻¹.trace) ∧
      ∃ h : Fin 2 → ℕ, (∑ i,h i)=2*m+1 ∧
        let Q := ∑ i, (h i:ℝ) • outer (v i)
        0 < Q.det ∧ Q⁻¹.trace = 2*k/(k^2-1) := by
  let k := 2*(m:ℝ)+1
  have hk : 3≤k := by
    have H : (1:ℝ)≤m := by exact_mod_cast hm
    dsimp [k]
    linarith
  have sums (a : Fin 2 → ℝ) : (∑ i,a i • outer (oddRows i)) =
      info (a 0+a 1) (a 0-a 1) 0 := by
    rw [Fin.sum_univ_two,oddRow0,oddRow1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [info,smul_eq_mul] <;> ring
  have total (h : Fin 2 → ℕ) (hs : ∑ i,h i=2*m+1) :
      (∑ i,(h i:ℝ) • outer (oddRows i)) = info k ((h 0:ℝ)-(h 1:ℝ)) 0 := by
    rw [sums]
    congr 1
    rw [Fin.sum_univ_two] at hs
    dsimp [k]
    exact_mod_cast hs
  refine ⟨fun _ => 1/2,oddRows,fun _ => by norm_num,?_,?_,?_,?_⟩
  · norm_num [Fin.sum_univ_two]
  · rw [sums]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [info,Matrix.one_apply]
  · intro h hs
    dsimp only
    rw [total h hs,info_det,info_cost]
    intro hp
    have hn : h 0 ≠ h 1 := by rw [Fin.sum_univ_two] at hs; omega
    have hsq : 1 ≤ ((h 0:ℝ)-(h 1:ℝ))^2 := by
      rcases lt_or_gt_of_ne hn with he | he
      · have H : (h 0:ℝ)+1 ≤ h 1 := by exact_mod_cast he
        nlinarith only [mul_nonneg (show 0≤(h 1:ℝ)-h 0-1 by linarith)
          (show 0≤(h 1:ℝ)-h 0+1 by linarith)]
      · have H : (h 1:ℝ)+1 ≤ h 0 := by exact_mod_cast he
        nlinarith only [mul_nonneg (show 0≤(h 0:ℝ)-h 1-1 by linarith)
          (show 0≤(h 0:ℝ)-h 1+1 by linarith)]
    exact div_le_div_of_nonneg_left (by linarith only [hk]) hp (by linarith only [hsq,sq_nonneg (0:ℝ)])
  · let h : Fin 2 → ℕ := Fin.cases (m+1) (fun _ => m)
    have hs : ∑ i,h i=2*m+1 := by
      rw [Fin.sum_univ_two]
      change (m+1)+m=2*m+1
      omega
    refine ⟨h,hs,?_⟩
    dsimp only
    rw [total h hs]
    have e : (h 0:ℝ)-(h 1:ℝ)=1 := by
      change ((m+1:ℕ):ℝ)-(m:ℝ)=1
      push_cast
      ring
    rw [e,info_det,info_cost]
    constructor
    · simp only [one_pow,zero_pow (by decide : 2≠0),sub_zero]
      nlinarith only [hk,sq_nonneg (k-3)]
    · norm_num [k]

#print axioms odd_planar_lower
end
end VolumePaper.PlanarSpikeEnd
