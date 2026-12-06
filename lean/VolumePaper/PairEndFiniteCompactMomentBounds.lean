import VolumePaper.PairEndFiniteCompactArithmetic
import VolumePaper.PairEndDirectUpperMomentBounds
import VolumePaper.PairEndDirectBoxTilts

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
noncomputable section

private theorem upper_int_ratio (x k : ℤ) {j : ℕ} (jp : 0<j) :
    (k:ℝ)*realUnit x/(j:ℝ)≤realUnit (updiv (k*x) j) := by
  simpa only [unit_int_multiple] using rounded_divisor_upper (k*x) jp

theorem finite_moment_encoding (B : Box) (x : Point) (bx : inside B x) (f : feasible x)
    (domain : boxDomain B) (d : ℕ) (d2 : 2≤d) :
    let q := moments (d+2) B
    realUnit q.lower≤finiteU d x.a x.j ∧ finiteU d x.a x.j≤realUnit q.upper ∧
      finiteV d x.a x.j≤realUnit q.third := by
  let r := S-B.a0-B.j0
  let R := 1-x.a-x.j
  let miss := (bounds B).miss
  obtain ⟨al,au⟩ := enclosed_real bx.2.2.1
  obtain ⟨jl,ju⟩ := enclosed_real bx.2.2.2
  have ai := realUnit_nonneg domain.2.2.2.2.1
  have ji := realUnit_nonneg domain.2.2.2.2.2.2.1
  have a0 := ai.trans al
  have j0 := ji.trans jl
  have rr : R≤realUnit r := by dsimp [R,r];simp only [realUnit_sub,realUnit_scale];linarith only [al,jl]
  have rp : 0≤R := by dsimp [R];linarith only [f.2.2]
  have rp' := rp.trans rr
  have mr : realUnit miss≤R := box_missing_mass B x bx f
  have m0 : 0≤realUnit miss := by
    change 0≤realUnit (max 0 _)
    rw [realUnit_max,realUnit_zero];exact le_max_left _ _
  have lo (t i : ℤ) (a : ℝ) (nn : 0≤realUnit t) (j : realUnit t≤a) (ij : t=i) :
      realUnit (md t i)≤a^2 := by
    subst i
    rw [pow_two]
    exact (rounded_product_lower _ _).trans (mul_le_mul j j nn (nn.trans j))
  have hi (t : ℤ) (a : ℝ) (nn : 0≤a) (j : a≤realUnit t) : a^2≤realUnit (mu t t) := by
    rw [pow_two];exact (mul_le_mul j j nn (nn.trans j)).trans (rounded_product_upper _ _)
  have pos : 0<d := by omega
  have dp : (0:ℝ)<d := by exact_mod_cast pos
  have ars := hi _ _ a0 au
  have jrs := hi _ _ j0 ju
  have als := lo _ _ _ ai al rfl
  have jls := lo _ _ _ ji jl rfl
  have rs := hi _ _ rp rr
  have ms := lo _ _ _ m0 mr rfl
  have rm := (div_le_div_of_nonneg_right rs dp.le).trans (rounded_divisor_upper (mu r r) pos)
  have ml := (rounded_divisor_lower (md miss miss) pos).trans (div_le_div_of_nonneg_right ms dp.le)
  have dl := rounded_divisor_lower (S-mu B.a1 B.a1-mu B.j1 B.j1-updiv (mu r r) d) (y:=2) (by decide)
  have du := rounded_divisor_upper (S-md B.a0 B.a0-md B.j0 B.j0-(md miss miss)/(d:ℤ)) (y:=2) (by decide)
  simp only [realUnit_sub,realUnit_scale,Nat.cast_ofNat] at dl du
  have ar : x.a*x.j*R≤realUnit (mu (mu B.a1 B.j1) r) := by
    have p := (mul_le_mul au ju j0 (a0.trans au)).trans (rounded_product_upper _ _)
    exact (mul_le_mul p rr rp ((mul_nonneg a0 j0).trans p)).trans (rounded_product_upper _ _)
  have cr : R^3≤realUnit (mu (mu r r) r) := by
    rw [pow_succ];exact (mul_le_mul rs rr rp ((sq_nonneg _).trans rs)).trans (rounded_product_upper _ _)
  have qr : (x.a+x.j)*R^2≤realUnit (mu (B.a1+B.j1) (mu r r)) := by
    have s : x.a+x.j≤realUnit (B.a1+B.j1) := by rw [realUnit_add];exact add_le_add au ju
    exact (mul_le_mul s rs (sq_nonneg _) ((add_nonneg a0 j0).trans s)).trans (rounded_product_upper _ _)
  have d' : (2:ℝ)≤d := by exact_mod_cast d2
  have p1 : 0≤(d:ℝ)-1 := by linarith only [d']
  have p2 : 0≤(d:ℝ)-2 := by linarith only [d']
  have uv := upper_int_ratio (mu (B.a1+B.j1) (mu r r)) ((d:ℤ)-1) (j:=2*d) (by omega)
  have cv := upper_int_ratio (mu (mu r r) r) (((d:ℤ)-1)*((d:ℤ)-2)) (j:=6*d*d) (by positivity)
  push_cast at uv cv
  have ea := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qr p1) (show 0≤2*(d:ℝ) by positivity)).trans uv
  have eb := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cr (mul_nonneg p1 p2)) (show 0≤6*(d:ℝ)*d by positivity)).trans cv
  have dc : d+2-2=d := by omega
  dsimp only [moments];rw [dc]
  refine ⟨?_,?_,?_⟩
  · change _≤(1-x.a^2-x.j^2-R^2/d)/2
    linarith only [dl,ars,jrs,rm]
  · change (1-x.a^2-x.j^2-R^2/d)/2≤_
    linarith only [du,als,jls,ml]
  · change x.a*x.j*R+(x.a+x.j)*((d:ℝ)-1)*R^2/(2*d)+((d:ℝ)-1)*((d:ℝ)-2)*R^3/(6*(d:ℝ)^2)≤_
    rw [realUnit_add,realUnit_add]
    convert add_le_add (add_le_add ar ea) eb using 1 <;> push_cast <;> ring

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

