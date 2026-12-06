import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace VolumePlanar
open Finset
set_option maxHeartbeats 1200000

noncomputable def inner {n : ℕ} (f g : Fin n → ℝ) : ℝ := ∑ i, f i * g i
noncomputable def mass {n : ℕ} (f : Fin n → ℝ) : ℝ := ∑ i, f i
noncomputable def lev {n : ℕ} (u v : Fin n → ℝ) (i : Fin n) : ℝ := u i ^ 2 + v i ^ 2
noncomputable def minor {n : ℕ} (u v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (u i * v j - v i * u j)^2

private theorem inner_sym {n : ℕ} (f g : Fin n → ℝ) : inner f g = inner g f := by
  simp only [inner, mul_comm]

private theorem mass_lin {n : ℕ} (f g : Fin n → ℝ) (a b : ℝ) :
    mass (fun i => a*f i+b*g i) = a*mass f+b*mass g := by
  simp [mass, sum_add_distrib, mul_sum]

private theorem inner_lin {n : ℕ} (f g h : Fin n → ℝ) (a b : ℝ) :
    inner f (fun i => a*g i+b*h i) = a*inner f g+b*inner f h := by
  unfold inner
  simp_rw [show ∀ i, f i*(a*g i+b*h i)=a*(f i*g i)+b*(f i*h i) by intro; ring,
    sum_add_distrib, ← mul_sum]

private theorem polar (A B : ℝ) : ∃ c s : ℝ, c^2+s^2=1 ∧ -s*A+c*B=0 := by
  by_cases h : A^2+B^2=0
  · have hB : B=0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    exact ⟨1, 0, by ring, by simp [hB]⟩
  · have hp : 0 < A^2+B^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    let z := Real.sqrt (A^2+B^2)
    have hz : z ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
    have hzz : z^2=A^2+B^2 := Real.sq_sqrt hp.le
    exact ⟨A/z, B/z, by field_simp; nlinarith, by field_simp; ring⟩

private theorem separation {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i, ∑ j, f i*g j) = mass f*mass g := by simp_rw [← mul_sum, ← sum_mul]; rfl

private theorem gramMoment {n : ℕ} (r x y : Fin n → ℝ) :
    (∑ i, ∑ j, (r i*r j-x i*x j-y i*y j)^2) =
    (inner r r)^2 -2*(inner r x)^2 -2*(inner r y)^2+
    (inner x x)^2 +2*(inner x y)^2+(inner y y)^2 := by
  have h (i j : Fin n) : (r i*r j-x i*x j-y i*y j)^2 =
      (r i*r i)*(r j*r j)-2*((r i*x i)*(r j*x j))-2*((r i*y i)*(r j*y j))+
      (x i*x i)*(x j*x j)+2*((x i*y i)*(x j*y j))+(y i*y i)*(y j*y j) := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp_rw [← sum_mul]
  simp only [inner, sq]

/-- The ordered-pair fourth moment for an arbitrary real Parseval two-frame.
The two occurrences of each unordered pair explain the factor 2*n. -/
theorem fourthMoment {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ)
    (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0) :
    3 * inner (lev u v) (lev u v) ≤
    2 * (n : ℝ) * (∑ i, ∑ j, (minor u v i j)^2) := by
  let r := lev u v
  let X := fun i => u i^2-v i^2
  let Y := fun i => 2*(u i*v i)
  have hR : mass r=2 := by simpa [r,lev,mass,sq,sum_add_distrib,inner] using
      (show inner u u+inner v v=2 by rw [hu,hv]; norm_num)
  have hX : mass X=0 := by simpa [X,mass,sq,sum_sub_distrib,inner] using
      (show inner u u-inner v v=0 by rw [hu,hv]; ring)
  have hY : mass Y=0 := by simpa [Y,mass,inner,mul_sum] using
      (show 2*inner u v=0 by rw [huv]; ring)
  obtain ⟨c,s,hcs,hort⟩ := polar (inner r X) (inner r Y)
  let x := fun i => c*X i+s*Y i
  let y := fun i => (-s)*X i+c*Y i
  have hx : mass x=0 := by rw [show mass x=_ from mass_lin X Y c s,hX,hY]; ring
  have hry : inner r y=0 := by rw [show inner r y=_ from inner_lin r X Y (-s) c]; exact hort
  have rot (i j : Fin n) : x i*x j+y i*y j=(X i*X j+Y i*Y j) := by
    calc
      _ = (c^2+s^2)*(X i*X j+Y i*Y j) := by dsimp [x,y]; ring
      _ = _ := by rw [hcs,one_mul]
  have pair (i j : Fin n) : r i*r j-x i*x j-y i*y j=2*minor u v i j := by
    rw [sub_sub,rot]; dsimp [r,lev,X,Y,minor]; ring
  have norm : inner r r=inner x x+inner y y := by
    unfold inner
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [rot]
    dsimp [r,lev,X,Y]; ring
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c0 : ℝ := 2/n
  have hc0 : c0*(n:ℝ)=2 := by dsimp [c0]; field_simp
  have cent : inner (fun i => r i-c0) x=inner r x := by
    simp only [inner,sub_mul,sum_sub_distrib,← mul_sum]
    change inner r x - c0*mass x=inner r x
    rw [hx]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => r i-c0) x
  have centNorm : (∑ i, (r i-c0)^2) = inner r r-2*c0 := by
    simp_rw [show ∀ i, (r i-c0)^2=r i*r i-2*c0*r i+c0^2 by intro; ring,
      sum_add_distrib,sum_sub_distrib,← mul_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change inner r r-2*c0*mass r+n*c0^2=_
    rw [hR]
    nlinarith [congrArg (fun z : ℝ => z*c0) hc0]
  have cs' : (inner r x)^2 ≤ (inner r r-2*c0)*inner x x := by
    rw [← cent]
    rw [← centNorm]
    simpa only [inner,sq] using cs
  have sqsum : 0 ≤ inner r r-2*c0 := by
    rw [← centNorm]; exact sum_nonneg (fun i _ => sq_nonneg _)
  have gm := gramMoment r x y
  simp_rw [pair, mul_pow, ← mul_sum] at gm
  rw [hry] at gm
  have key : 4*(∑ i, ∑ j, minor u v i j ^ 2) ≥
      2*(inner y y)^2+4*c0*inner x x := by
    rw [norm] at cs' gm
    nlinarith [sq_nonneg (inner x y)]
  have scalar : 0 ≤ (inner y y-c0)^2 := sq_nonneg _
  have cpos : 0 ≤ c0 := by dsimp [c0]; positivity
  have final : 3*c0*inner r r ≤ 4*(∑ i, ∑ j, minor u v i j ^ 2) := by
    rw [norm] at sqsum ⊢
    nlinarith [mul_nonneg cpos sqsum]
  have mult := mul_le_mul_of_nonneg_left final hn'.le
  change 3*inner r r ≤ _
  nlinarith only [mult, congrArg (fun z : ℝ => z * inner r r) hc0]


/-- The sum of all one-row extensions of a fixed squared minor. -/
theorem row_mass {n : ℕ} (u v : Fin n → ℝ)
    (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0) (i : Fin n) :
    (∑ j, minor u v i j) = lev u v i := by
  have hj (j : Fin n) : minor u v i j =
      u i^2*(v j*v j) + v i^2*(u j*u j) - (2*u i*v i)*(u j*v j) := by
    dsimp [minor]; ring
  simp_rw [hj, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change u i^2 * inner v v + v i^2 * inner u u - (2*u i*v i)*inner u v=_
  simp [hu,hv,huv,lev]

/-- Finite-contrast inverse-Frobenius pair bound for every real Parseval
two-frame. The numerator and denominator on the left are the actual
trace and determinant of the selected positive 2-by-2 compression. -/
theorem finite_pair {n : ℕ} (hn : 0<n) (u v : Fin n → ℝ)
    (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0)
    (t : ℝ) (ht : 0<t) :
    ∃ i j : Fin n, i ≠ j ∧
      (2*t+lev u v i+lev u v j)/(t^2+t*(lev u v i+lev u v j)+minor u v i j) ≤
      (2*n^2*t+4*n)/(n^2*t^2+4*n*t+3) := by
  let N : ℝ := n
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  let r := lev u v
  let w := minor u v
  let S := inner r r
  let A : ℝ := ∑ i, ∑ j, w i j ^ 2
  let P := N^2*t^2+4*N*t+3
  let B := 2*N^2*t+4*N
  have hp : 0<P := by dsimp [P]; positivity
  have hw (i j) : 0 ≤ w i j := sq_nonneg _
  have hmass : mass r=2 := by simpa [r,lev,mass,sq,sum_add_distrib,inner] using
      (show inner u u+inner v v=2 by rw [hu,hv]; norm_num)
  have wr (i) : (∑ j, w i j)=r i := row_mass u v hu hv huv i
  have wsum : (∑ i, ∑ j, w i j) = 2 := by simp_rw [wr]; exact hmass
  have sr : (∑ i, ∑ j, r i * w i j) = S := by simp_rw [← mul_sum,wr]; rfl
  have symmetry (i j) : w j i=w i j := by dsimp [w,minor]; ring
  have sc : (∑ i, ∑ j, r j*w i j) = S := by
    rw [sum_comm]; simpa only [symmetry] using sr
  have fm : 3*S ≤ 2*N*A := fourthMoment hn u v hu hv huv
  have spread : 4 ≤ N*S := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) r
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    change (mass r)^2 ≤ N*∑ i, r i ^2 at hh
    rw [hmass] at hh
    norm_num [S,inner,sq] at hh ⊢; exact hh
  let W := fun i j => w i j*((2*t+r i+r j)*P-B*(t^2+t*(r i+r j)+w i j))
  have formula : (∑ i, ∑ j, W i j) =
      (2*t*P-B*t^2)*2 + (P-B*t)*S + (P-B*t)*S - B*A := by
    have hh (i j) : W i j=(2*t*P-B*t^2)*w i j+
        (P-B*t)*(r i*w i j)+(P-B*t)*(r j*w i j)-B*w i j^2 := by dsimp [W]; ring
    simp_rw [hh,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [wsum,sc]; simp_rw [wr]; rfl
  have hscore : (∑ i, ∑ j, W i j) ≤ 0 := by
    rw [formula]
    dsimp [P,B]
    have fpos : 0 ≤ (2*N*t+4)/2 := by positivity
    have spos : 0 ≤ t*(2*N*t+3) := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr fm) fpos,
      mul_nonneg (sub_nonneg.mpr spread) spos]
  by_contra h
  push Not at h
  have ps (i j) (hwij : 0<w i j) : 0 < W i j := by
    have hne : i ≠ j := by
      intro e; subst j; simp [w,minor,mul_comm] at hwij
    have den : 0 < t^2+t*(r i+r j)+w i j := by
      have hr (k) : 0 ≤ r k := by dsimp [r,lev]; positivity
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (mul_nonneg ht.le (add_nonneg (hr i) (hr j)))) (hw i j)
    have bad : B/P < (2*t+r i+r j)/(t^2+t*(r i+r j)+w i j) := h i j hne
    have hh := (div_lt_div_iff₀ hp den).mp bad
    exact mul_pos hwij (sub_pos.mpr hh)
  have non (i j) : 0 ≤ W i j := by
    by_cases h0 : w i j=0
    · simp [W,h0]
    · exact (ps i j (lt_of_le_of_ne (hw i j) (Ne.symm h0))).le
  have anypos : ∃ i j, 0<w i j := by
    by_contra! h0
    have zero (i j) : w i j=0 := le_antisymm (h0 i j) (hw i j)
    simp [zero] at wsum
  obtain ⟨i,j,hij⟩ := anypos
  have hj := single_le_sum (f:=fun l => W i l) (fun l _ => non i l) (mem_univ j)
  have hi := single_le_sum (f:=fun l => ∑ l', W l l')
      (fun l _ => sum_nonneg (fun l' _ => non l l')) (mem_univ i)
  linarith [ps i j hij]

#print axioms fourthMoment
#print axioms finite_pair
end VolumePlanar


