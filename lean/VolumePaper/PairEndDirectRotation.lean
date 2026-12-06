import VolumePaper.PairEndDirectArc
import VolumePaper.PairEndDirectCovFloor

namespace VolumePaper.PairEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators Classical Real
noncomputable section

/-- One common real rotation controls the small-head coordinate of all three
symmetric interpolation matrices. The matrices may have repeated eigenvalues. -/
theorem three_covariance_rotation (C : Fin 3 → Square 2) (g η : ℝ)
    (floor : ∀i,(C i-g • 1).PosSemidef) (trace : ∀i,(C i).trace=η) :
    ∃R : Square 2,Orthogonal R ∧ ∀i,(Rᵀ*C i*R) 1 1≤3*η/4-g/2 := by
  let x i := C i 0 0-C i 1 1
  let y i := 2*C i 0 1
  let rad i := Real.sqrt ((x i)^2+(y i)^2)
  have rs i : (rad i)^2=(x i)^2+(y i)^2 := Real.sq_sqrt (by positivity)
  have rp i : 0≤rad i := Real.sqrt_nonneg _
  have sym i : C i 1 0=C i 0 1 := by
    have h := congrFun (congrFun (floor i).isHermitian.eq 0) 1
    simpa [Matrix.one_apply,Matrix.conjTranspose_apply,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide] using h
  have tr i : C i 0 0+C i 1 1=η := by simpa [Matrix.trace,Fin.sum_univ_two] using trace i
  have cap i : rad i≤η-2*g := by
    have dt := (floor i).det_nonneg
    rw [Matrix.det_fin_two] at dt
    simp [Matrix.one_apply,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,sym] at dt
    have p0 := (floor i).diag_nonneg (i:=0)
    have p1 := (floor i).diag_nonneg (i:=1)
    simp [Matrix.one_apply] at p0 p1
    have non : 0≤η-2*g := by linarith only [tr i,p0,p1]
    have bound : (rad i)^2≤(η-2*g)^2 := by rw [rs,←tr i];dsimp [x,y]; nlinarith only [dt]
    exact (sq_le_sq₀ (rp i) non).mp bound
  have args i : ∃u : ℝ,0≤u ∧ u≤2*π ∧ x i=rad i*Real.cos u ∧ y i=rad i*Real.sin u := by
    by_cases e : rad i=0
    · have z := rs i
      rw [e,zero_pow (by decide)] at z
      have xa : (x i)^2=0 := by linarith only [z,sq_nonneg (x i),sq_nonneg (y i)]
      have ya : (y i)^2=0 := by linarith only [z,sq_nonneg (x i),sq_nonneg (y i)]
      exact ⟨0,le_rfl,by positivity,by simpa [e] using (eq_zero_of_pow_eq_zero xa),
        by simpa [e] using (eq_zero_of_pow_eq_zero ya)⟩
    · obtain ⟨u,ul,uh,co,si⟩ := full_circle_phase (x i/rad i) (y i/rad i) (by
        field_simp [e];nlinarith only [rs i])
      refine ⟨u,ul,uh,?_,?_⟩ <;> first
        | rw [co,mul_div_cancel₀ _ e]
        | rw [si,mul_div_cancel₀ _ e]
        | rw [co];field_simp [e]
        | rw [si];field_simp [e]
  choose α al ah co si using args
  obtain ⟨θ,avoid⟩ := three_arc_gap α al ah
  let s := Real.sin (θ/2)
  let t := Real.cos (θ/2)
  let R : Square 2 := !![s,t;-t,s]
  have norm : s^2+t^2=1 := Real.sin_sq_add_cos_sq _
  have ort : Orthogonal R := by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [R,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> nlinarith only [norm]
  refine ⟨R,ort,?_⟩
  intro i
  have ct : Real.cos θ=t^2-s^2 := by rw [show θ=2*(θ/2) by ring,Real.cos_two_mul];change _=t^2-s^2;nlinarith only [norm]
  have st : Real.sin θ=2*s*t := by conv_lhs => rw [show θ=2*(θ/2) by ring,Real.sin_two_mul]
  have inequality := mul_le_mul_of_nonneg_left (avoid i) (rp i)
  rw [Real.cos_sub,mul_add,←mul_assoc,←mul_assoc,mul_comm (rad i) (Real.cos θ),mul_comm (rad i) (Real.sin θ),
    mul_assoc,mul_assoc,←co,←si,ct,st] at inequality
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
  change (t*C i 0 0+s*C i 1 0)*t+(t*C i 0 1+s*C i 1 1)*s≤_
  dsimp [x,y] at inequality
  rw [sym]
  nlinarith only [inequality,cap i,tr i,congrArg (fun z => z*C i 0 0) norm,congrArg (fun z => z*C i 1 1) norm]

end
end VolumePaper.PairEnd

