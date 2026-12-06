import VolumePaper.FixedEndPairFrameLeverages
import VolumePaper.PairEndPlanarClusters

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar VolumePaper.Model Finset Real
open scoped Real BigOperators Topology
noncomputable section

/-- Normalize the doubled row angles relative to a prescribed original row.
Their weighted center is zero and each cosine records the actual
two-row squared determinant of the physical frame. -/
theorem doubled_frame_phases {n : ℕ} (U : RMat n 2) (hU : Parseval U) (i₀ : Fin n)
    (rp : ∀i,0<lev (U · 0) (U · 1) i) :
    let r := lev (U · 0) (U · 1)
    ∃φ : Fin n→ℝ,φ i₀=0 ∧ (∀i,0≤φ i ∧ φ i≤2*π) ∧
      (∑i,r i*cos (φ i))=0 ∧ (∑i,r i*sin (φ i))=0 ∧
      ∀i j,r i*r j*(1-cos (φ i-φ j))=2*minor (U · 0) (U · 1) i j := by
  classical
  let r := lev (U · 0) (U · 1)
  let X i := (U i 0)^2-(U i 1)^2
  let Y i := 2*(U i 0*U i 1)
  have rne i : r i≠0 := (rp i).ne'
  let x i := X i/r i
  let y i := Y i/r i
  have unit i : x i^2+y i^2=1 := by
    dsimp [x,y]
    field_simp [rne i]
    dsimp [r,lev,X,Y]; ring
  let a i := x i*x i₀+y i*y i₀
  let b i := y i*x i₀-x i*y i₀
  have ab i : a i^2+b i^2=1 := by
    calc
      _=(x i^2+y i^2)*(x i₀^2+y i₀^2) := by dsimp [a,b]; ring
      _=1 := by rw [unit,unit,one_mul]
  have phases i : ∃z : ℝ,(i=i₀ → z=0) ∧ (0≤z ∧ z≤2*π) ∧ cos z=a i ∧ sin z=b i := by
    by_cases h : i=i₀
    · subst i
      exact ⟨0,fun _ => rfl,⟨le_rfl,by positivity⟩,by simpa [a,sq] using (unit i₀).symm,by simp [b,mul_comm]⟩
    obtain ⟨z,z0,z2,za,zb⟩ := PairEnd.full_circle_phase (a i) (b i) (ab i)
    exact ⟨z,fun e => False.elim (h e),⟨z0,z2⟩,za,zb⟩
  choose φ φ0 ranges ca sb using phases
  have sx : ∑i,X i=0 := by
    have u : inner (U · 0) (U · 0)=1 := by simpa using PairSharp.gram_entries hU 0 0
    have v : inner (U · 1) (U · 1)=1 := by simpa using PairSharp.gram_entries hU 1 1
    simp [X,VolumePlanar.inner,sq,sum_sub_distrib] at u v ⊢
    linarith only [u,v]
  have sy : ∑i,Y i=0 := by
    have uv : inner (U · 0) (U · 1)=0 := by simpa using PairSharp.gram_entries hU 0 1
    change ∑i,2*(U i 0*U i 1)=0
    simpa only [←mul_sum,show ∑i,U i 0*U i 1=0 from uv,mul_zero]
  have xx i : r i*x i=X i := by dsimp [x]; field_simp [rne i]
  have yy i : r i*y i=Y i := by dsimp [y]; field_simp [rne i]
  have dot i j : cos (φ i-φ j)=x i*x j+y i*y j := by
    rw [Real.cos_sub,ca,ca,sb,sb]
    calc
      _=(x i*x j+y i*y j)*(x i₀^2+y i₀^2) := by dsimp [a,b]; ring
      _=_ := by rw [unit,mul_one]
  refine ⟨φ,φ0 i₀ rfl,ranges,?_,?_,?_⟩
  · change ∑i,r i*cos (φ i)=0
    simp_rw [ca,show ∀i,r i*a i=(r i*x i)*x i₀+(r i*y i)*y i₀ by intro; dsimp [a]; ring,
      xx,yy,sum_add_distrib,←sum_mul,sx,sy]
    ring
  · change ∑i,r i*sin (φ i)=0
    simp_rw [sb,show ∀i,r i*b i=(r i*y i)*x i₀-(r i*x i)*y i₀ by intro; dsimp [b]; ring,
      xx,yy,sum_sub_distrib,←sum_mul,sx,sy]
    ring
  · intro i j
    rw [dot]
    change r i*r j*(1-(x i*x j+y i*y j))=_
    rw [show r i*r j*(1-(x i*x j+y i*y j))=r i*r j-(r i*x i)*(r j*x j)-(r i*y i)*(r j*y j) by ring,
      xx,xx,yy,yy]
    dsimp [r,lev,X,Y,minor]
    ring

/-- The finite leverage and frame guarantees imply pairwise cosine
bounds for these same centered angles. -/
theorem frame_phase_bound_with_minors {n : ℕ} (U : RMat n 2) (hU : Parseval U) (i₀ : Fin n)
    (G τ : ℝ) (Gp : 0<G) (τp : 0<τ)
    (lower : ∀i,τ≤(n:ℝ)*lev (U · 0) (U · 1) i/2) (bound : (n:ℝ)*G≤basisCost U) :
    let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
    ∃φ : Fin n→ℝ,φ i₀=0 ∧ (∀i,0≤φ i ∧ φ i≤2*π) ∧
      (∑i,t i*cos (φ i))=0 ∧ (∑i,t i*sin (φ i))=0 ∧
      (∀ i j,G*(1-cos (φ i-φ j))≤1/(t i)+1/(t j)) ∧
      (∀ i j,1-2/(G*τ)≤cos (φ i-φ j)) ∧
      (∀ i j,lev (U · 0) (U · 1) i*lev (U · 0) (U · 1) j*(1-cos (φ i-φ j))=
        2*minor (U · 0) (U · 1) i j) := by
  let N : ℝ := n
  let r := lev (U · 0) (U · 1)
  let t i := N*r i/2
  have Np : 0<N := by dsimp [N]; exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i₀.isLt)
  have tp i : 0<t i := τp.trans_le (lower i)
  have rp i : 0<r i := by by_contra! h; exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Np.le h) (by norm_num))) (tp i)
  obtain ⟨φ,φ0,ranges,C,S,D⟩ := doubled_frame_phases U hU i₀ rp
  have sc (f : Fin n→ℝ) : ∑i,t i*f i=N/2*∑i,r i*f i := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by dsimp [t]; ring)
  have sl (i j) : G*(1-cos (φ i-φ j))≤1/(t i)+1/(t j) := by
    have pair := frame_pair_polynomial U G bound i j
    change N*G*minor (U · 0) (U · 1) i j≤r i+r j at pair
    have wp := mul_le_mul_of_nonneg_left pair (show 0≤N by positivity)
    have e := congrArg (fun a : ℝ => a*(N^2*G)) (D i j)
    change r i*r j*(1-cos (φ i-φ j))*(N^2*G)=_ at e
    rw [show 1/t i+1/t j=(t i+t j)/(t i*t j) by field_simp [(tp i).ne',(tp j).ne'] <;> ring]
    apply (le_div_iff₀ (mul_pos (tp i) (tp j))).2
    dsimp [t]
    nlinarith only [e,wp]
  refine ⟨φ,φ0,ranges,by rw [sc,C,mul_zero],by rw [sc,S,mul_zero],sl,?_,D⟩
  intro i j
  have cap (l : Fin n) : 1/(t l)≤1/τ := one_div_le_one_div_of_le τp (lower l)
  have result : G*(1-cos (φ i-φ j))≤2/τ := by nlinarith only [sl i j,cap i,cap j,show 2/τ=1/τ+1/τ by ring]
  have rz : G*(2/(G*τ))=2/τ := by field_simp
  rw [←rz] at result
  have got := (mul_le_mul_iff_right₀ Gp).mp result
  linarith only [got]

theorem frame_phase_bound {n : ℕ} (U : RMat n 2) (hU : Parseval U) (i₀ : Fin n)
    (G τ : ℝ) (Gp : 0<G) (τp : 0<τ)
    (lower : ∀i,τ≤(n:ℝ)*lev (U · 0) (U · 1) i/2) (bound : (n:ℝ)*G≤basisCost U) :
    let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
    ∃φ : Fin n→ℝ,φ i₀=0 ∧ (∀i,0≤φ i ∧ φ i≤2*π) ∧
      (∑i,t i*cos (φ i))=0 ∧ (∑i,t i*sin (φ i))=0 ∧
      (∀ i j,G*(1-cos (φ i-φ j))≤1/(t i)+1/(t j)) ∧
      (∀ i j,1-2/(G*τ)≤cos (φ i-φ j)) := by
  obtain ⟨φ,a,r,c,s,l,d,_⟩ := frame_phase_bound_with_minors U hU i₀ G τ Gp τp lower bound
  exact ⟨φ,a,r,c,s,l,d⟩

end
end VolumePaper.FixedEnd.PairLocal

