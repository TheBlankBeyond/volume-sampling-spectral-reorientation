import VolumePaper.FixedEndPairFrameLeverages
import VolumePaper.PairEndPlanarRowSlack
import Mathlib.Algebra.BigOperators.Field

namespace VolumePaper.FixedEnd.PairLocal
open VolumePaper.Model VolumePaper.PairEnd VolumePlanar Finset Real
open scoped BigOperators
noncomputable section

theorem sorted_triangle_symmetric {n : ℕ} (f : Fin n→Fin n→ℝ)
    (sym : ∀i j,f i j=f j i) (zero : ∀i,f i i=0) :
    (∑i,∑j,if i < j then f i j else 0)=(∑i,∑j,f i j)/2 := by
  have same : (∑i,∑j,if j < i then f i j else 0)=(∑i,∑j,if i < j then f i j else 0) := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [sym j i]))
  have spl (i j) : f i j=(if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,not_lt_of_ge h.le]
    · simp [zero]
    · simp [h,not_lt_of_ge h.le]
  have eq : (∑i,∑j,f i j)=(∑i,∑j,if i < j then f i j else 0)+(∑i,∑j,if j < i then f i j else 0) := by
    calc
      _=∑i,∑j,((if i < j then f i j else 0)+(if j < i then f i j else 0)) :=
        sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => spl i j))
      _=_ := by simp only [sum_add_distrib]
  linarith only [same,eq]

/-- Total weighted cross slack, counted once per unordered physical pair.
The theorem uses the actual frame determinant identity and the full
Parseval fourth-moment remainder. -/
theorem physical_planar_total_slack {n : ℕ} (hn : 0<n) (U : RMat n 2) (UP : Parseval U)
    (G c K : ℝ) (G0 : 0≤G) (c0 : 0≤c) (K0 : 0≤K)
    (near : 4/3-c/(n:ℝ)^2≤G) (θ : Fin n→ℝ)
    (rp : ∀i,0<lev (U · 0) (U · 1) i)
    (phase : ∀ i j,lev (U · 0) (U · 1) i*lev (U · 0) (U · 1) j*(1-cos (θ i-θ j))=
      2*minor (U · 0) (U · 1) i j)
    (var : ∑i,((n:ℝ)*lev (U · 0) (U · 1) i/2-1)^2≤K/(n:ℝ)) :
    let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
    (∑i,∑j,if i<j then (t i)^2*(t j)^2*(1-cos (θ i-θ j))*angularSlack G t θ i j else 0)≤
      (3/4)*c*(1+K/(n:ℝ)^2) := by
  let N : ℝ := n
  let r := lev (U · 0) (U · 1)
  let w := minor (U · 0) (U · 1)
  let t := fun i => N*r i/2
  let V := ∑i,(t i-1)^2
  let S := VolumePlanar.inner r r
  let A := ∑i,∑j,(w i j)^2
  let F (i j : Fin n) := (t i)^2*(t j)^2*(1-cos (θ i-θ j))*angularSlack G t θ i j
  have Np : 0<N := Nat.cast_pos.mpr hn
  have tp i : 0<t i := div_pos (mul_pos Np (rp i)) (by norm_num)
  have G1 : 4/3-c/N^2≤G := near
  have Vh : V≤K/N := var
  have hu : inner (U · 0) (U · 0)=1 := by simpa using PairSharp.gram_entries UP 0 0
  have hv : inner (U · 1) (U · 1)=1 := by simpa using PairSharp.gram_entries UP 1 1
  have huv : inner (U · 0) (U · 1)=0 := by simpa using PairSharp.gram_entries UP 0 1
  have massR : mass r=2 := by
    simpa [r,lev,mass,sq,sum_add_distrib,VolumePlanar.inner] using (show VolumePlanar.inner (U · 0) (U · 0)+VolumePlanar.inner (U · 1) (U · 1)=2 by rw [hu,hv]; norm_num)
  have rows i : ∑j,w i j=r i := row_mass _ _ hu hv huv i
  have L : (∑i,∑j,r i*w i j)=S := by simp_rw [←mul_sum,rows]; rfl
  have symw (i j) : w j i=w i j := by dsimp [w,minor]; ring
  have R : (∑i,∑j,r j*w i j)=S := by rw [sum_comm]; simpa only [symw] using L
  have two (i j) : F i j=N^3/4*(r i*w i j+r j*w i j)-N^4/4*G*(w i j)^2 := by
    have p : r i*r j*(1-cos (θ i-θ j))=2*w i j := phase i j
    let D := 1-cos (θ i-θ j)
    have pi : 0<r i := rp i
    have pj : 0<r j := rp j
    change r i*r j*D=2*w i j at p
    have dd : D=2*w i j/(r i*r j) := (eq_div_iff (mul_ne_zero pi.ne' pj.ne')).mpr (by linarith only [p])
    change (t i)^2*(t j)^2*D*((t i)⁻¹+(t j)⁻¹-G*D)=_
    rw [dd]
    dsimp only [t]
    field_simp [Np.ne',pi.ne',pj.ne']
    ring
  have Fsum : (∑i,∑j,F i j)=N^3/4*(2*S)-N^4/4*G*A := by
    simp_rw [two,sum_sub_distrib,←mul_sum,sum_add_distrib]
    rw [L,R]
    dsimp [A]
    ring
  have Fs (i j) : F i j=F j i := by rw [two,two,symw]; ring
  have Fz i : F i i=0 := by simp [F]
  have rem : 2*N*S-2≤N^2*A := planar_fourth_remainder hn _ _ hu hv huv
  have Ss : 0≤S := sum_nonneg (fun i _ => mul_self_nonneg _)
  have lowS : 4≤N*S := by
    have hx := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1:ℝ)) r
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hx
    change (mass r)^2≤N*(∑i,r i^2) at hx
    rw [massR] at hx
    exact (by norm_num at hx; simpa only [S,VolumePlanar.inner,sq] using hx)
  have rem' : (3/2)*N*S≤N^2*A := by linarith only [rem,lowS]
  have vform : V=N^2*S/4-N := by
    dsimp only [V,t]
    simp_rw [show ∀i,(N*r i/2-1)^2=(N^2/4)*(r i*r i)-N*r i+1 by intro; ring,
      sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change N^2/4*S-N*mass r+N=_
    rw [massR]
    ring
  have capS : N*S≤4*(1+K/N^2) := by
    rw [vform] at Vh
    have target : N*(N*S)≤N*(4*(1+K/N^2)) := by
      have e : N*(4*(1+K/N^2))=4*(N+K/N) := by field_simp [Np.ne'] <;> ring
      rw [e]
      nlinarith only [Vh]
    exact le_of_mul_le_mul_left target Np
  have fcap : (∑i,∑j,F i j)/2≤(3/16)*c*(N*S) := by
    rw [Fsum]
    have four := mul_le_mul_of_nonneg_left rem' (show 0≤N^2*G/8 by positivity)
    have near' : (4/3-G)*N^2≤c := by
      have h := mul_le_mul_of_nonneg_right (show 4/3-G≤c/N^2 by linarith only [G1]) (sq_nonneg N)
      rwa [div_mul_cancel₀ c (pow_ne_zero _ Np.ne')] at h
    have lift := mul_le_mul_of_nonneg_right near' (show 0≤(3/16)*N*S by positivity)
    nlinarith only [four,lift]
  dsimp only
  change (∑i,∑j,if i<j then F i j else 0)≤_
  rw [sorted_triangle_symmetric F Fs Fz]
  apply fcap.trans
  nlinarith only [mul_le_mul_of_nonneg_left capS (show 0≤(3/16)*c by positivity)]

#print axioms physical_planar_total_slack
end
end VolumePaper.FixedEnd.PairLocal
