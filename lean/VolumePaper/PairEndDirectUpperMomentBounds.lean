import VolumePaper.PairEndDirectUpperAbsolute
import VolumePaper.PairEndDirectUpperPhysicalMoments
import VolumePaper.PairEndDirectBoxDomain

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.PairEnd VolumePaper.Diffuse
noncomputable section

def momentUpper (B : Box) : ℤ :=
  updiv (S-md B.a0 B.a0-md B.j0 B.j0) 2

def thirdUpper (B : Box) : ℤ :=
  let r := S-B.a0-B.j0
  mu (mu B.a1 B.j1) r+updiv (mu (B.a1+B.j1) (mu r r)) 2+
    updiv (mu (mu r r) r) 6

/-- Enclose the three physical tail moments used by the checker. These
are valid inequalities for every spectrum in the box. -/
theorem rounded_tail_moment_bounds (B : Box) (x : Point) (bx : inside B x)
    (f : feasible x) (d : boxDomain B) (u t : ℝ) (u0 : 0≤u)
    (l₁ : (1-x.a)/2≤u) (l₂ : (1-x.a^2-x.j^2-x.j*(1-x.a-x.j))/2≤u)
    (h₃ : t≤x.a*x.j*(1-x.a-x.j)+(x.a+x.j)*(1-x.a-x.j)^2/2+(1-x.a-x.j)^3/6) :
    realUnit (bounds B).low≤u ∧ (1-x.a^2-x.j^2)/2≤realUnit (momentUpper B) ∧
      t≤realUnit (thirdUpper B) := by
  obtain ⟨_,_,ha,hj⟩ := bx
  obtain ⟨al,au⟩ := enclosed_real ha
  obtain ⟨jl,ju⟩ := enclosed_real hj
  have a0 : 0≤x.a := (realUnit_nonneg d.2.2.2.2.1).trans al
  have j0 : 0≤x.j := (realUnit_nonneg d.2.2.2.2.2.2.1).trans jl
  let r := S-B.a0-B.j0
  let R := 1-x.a-x.j
  have rr : R≤realUnit r := by
    simp only [R,r,realUnit_sub,realUnit_scale]
    linarith only [al,jl]
  have rp : 0≤R := by dsimp [R]; linarith only [f.2.2]
  have rp' : 0≤realUnit r := rp.trans rr
  have al₂ : realUnit (md B.a0 B.a0)≤x.a^2 := by
    rw [pow_two]
    exact (rounded_product_lower _ _).trans (mul_le_mul al al
      (realUnit_nonneg d.2.2.2.2.1) a0)
  have jl₂ : realUnit (md B.j0 B.j0)≤x.j^2 := by
    rw [pow_two]
    exact (rounded_product_lower _ _).trans (mul_le_mul jl jl
      (realUnit_nonneg d.2.2.2.2.2.2.1) j0)
  have au₂ : x.a^2≤realUnit (mu B.a1 B.a1) := by
    rw [pow_two]
    exact (mul_le_mul au au a0 (a0.trans au)).trans (rounded_product_upper _ _)
  have ju₂ : x.j^2≤realUnit (mu B.j1 B.j1) := by
    rw [pow_two]
    exact (mul_le_mul ju ju j0 (j0.trans ju)).trans (rounded_product_upper _ _)
  have jr : x.j*R≤realUnit (mu B.j1 r) :=
    (mul_le_mul ju rr rp (j0.trans ju)).trans (rounded_product_upper _ _)
  constructor
  · change realUnit (max (max 0 ((S-B.a1)/2))
      ((S-mu B.a1 B.a1-mu B.j1 B.j1-mu B.j1 r)/2))≤u
    simp only [realUnit_max,realUnit_zero,max_le_iff]
    have ro₁ := rounded_divisor_lower (S-B.a1) (y:=2) (by decide)
    have ro₂ := rounded_divisor_lower (S-mu B.a1 B.a1-mu B.j1 B.j1-mu B.j1 r) (y:=2) (by decide)
    push_cast at ro₁ ro₂
    simp only [realUnit_sub,realUnit_scale] at ro₁ ro₂
    exact ⟨⟨u0,by linarith only [ro₁,au,l₁]⟩,by
      change (1-x.a^2-x.j^2-x.j*R)/2≤u at l₂
      linarith only [ro₂,au₂,ju₂,jr,l₂]⟩
  · constructor
    · have ro := rounded_divisor_upper (S-md B.a0 B.a0-md B.j0 B.j0) (y:=2) (by decide)
      push_cast at ro
      simp only [realUnit_sub,realUnit_scale] at ro
      exact (show (1-x.a^2-x.j^2)/2≤(1-realUnit (md B.a0 B.a0)-realUnit (md B.j0 B.j0))/2 by
        linarith only [al₂,jl₂]).trans ro
    · have ar : x.a*x.j*R≤realUnit (mu (mu B.a1 B.j1) r) := by
        have p := (mul_le_mul au ju j0 (a0.trans au)).trans (rounded_product_upper B.a1 B.j1)
        exact (mul_le_mul p rr rp ((mul_nonneg a0 j0).trans p)).trans
          (rounded_product_upper (mu B.a1 B.j1) r)
      have s2 : R^2≤realUnit (mu r r) := by
        rw [pow_two]
        exact (mul_le_mul rr rr rp rp').trans (rounded_product_upper _ _)
      have s3 : R^3≤realUnit (mu (mu r r) r) := by
        rw [pow_succ]
        exact (mul_le_mul s2 rr rp ((sq_nonneg R).trans s2)).trans (rounded_product_upper _ _)
      have v2 : (x.a+x.j)*R^2≤realUnit (mu (B.a1+B.j1) (mu r r)) := by
        have e : x.a+x.j≤realUnit (B.a1+B.j1) := by rw [realUnit_add]; exact add_le_add au ju
        exact (mul_le_mul e s2 (sq_nonneg _) ((add_nonneg a0 j0).trans e)).trans
          (rounded_product_upper _ _)
      have div2 := rounded_divisor_upper (mu (B.a1+B.j1) (mu r r)) (y:=2) (by decide)
      have div3 := rounded_divisor_upper (mu (mu r r) r) (y:=6) (by decide)
      push_cast at div2 div3
      change t≤x.a*x.j*R+(x.a+x.j)*R^2/2+R^3/6 at h₃
      change t≤realUnit (mu (mu B.a1 B.j1) r+updiv (mu (B.a1+B.j1) (mu r r)) 2+
        updiv (mu (mu r r) r) 6)
      rw [realUnit_add,realUnit_add]
      linarith only [ar,v2,s3,div2,div3,h₃]

#print axioms rounded_tail_moment_bounds
end
end VolumePaper.PairEnd.DirectCover
