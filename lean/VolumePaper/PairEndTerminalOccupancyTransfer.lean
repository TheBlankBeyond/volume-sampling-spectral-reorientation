import VolumePaper.PairEndOccupancy

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators

private theorem terminal_root_tangent (z x s : ℝ) (zp : 0<z)
    (x0 : 0≤x) (s0 : 0≤s) :
    x/(z+2*x) ≤ s/(z+2*s)+z/(z+2*s)^2*(x-s) := by
  have px : 0<z+2*x := by positivity
  have ps : 0<z+2*s := by positivity
  have pp : 0<(z+2*x)*(z+2*s)^2 := mul_pos px (by positivity)
  have dif : s/(z+2*s)+z/(z+2*s)^2*(x-s)-x/(z+2*x)=
      2*z*(x-s)^2/((z+2*x)*(z+2*s)^2) := by
    field_simp [px.ne',ps.ne']
    ring
  exact sub_nonneg.mp (dif ▸ div_nonneg (by positivity) pp.le)

/-- The root is bounded below by the smallest root of the explicit
prefix-loaded configurations in the mixture. The weights and the loads
are treated on the same real simplex. -/
theorem terminal_root_barycenter_lower {p g : ℕ} (w : Fin p→ℝ)
    (V : Fin p→Fin g→ℝ) (Y : Fin g→ℝ) (z L : ℝ)
    (w0 : ∀ i,0≤w i) (w1 : ∑ i,w i=1)
    (v0 : ∀ i j,0≤V i j) (y0 : ∀ j,0<Y j) (gn : 0<g)
    (average : ∀ j,Y j=∑ i,w i*V i j)
    (zp : 0<z) (lp : 0<L)
    (rY : ∑ j,Y j/(z+2*Y j)=1)
    (test : ∀ i,1≤∑ j,V i j/(L+2*V i j)) :
    L≤z := by
  have tangent (j : Fin g) :
      ∑ i,w i*(V i j/(L+2*V i j))≤Y j/(L+2*Y j) := by
    let t := L/(L+2*Y j)^2
    have h (i : Fin p) : V i j/(L+2*V i j)≤Y j/(L+2*Y j)+t*(V i j-Y j) :=
      terminal_root_tangent L _ _ lp (v0 i j) (y0 j).le
    calc
      _ ≤ ∑ i,w i*(Y j/(L+2*Y j)+t*(V i j-Y j)) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (w0 i))
      _ = Y j/(L+2*Y j) := by
        simp_rw [mul_add,mul_left_comm (w _) t]
        rw [sum_add_distrib,←sum_mul,←mul_sum]
        simp_rw [mul_sub]
        rw [sum_sub_distrib,←sum_mul,←average j,w1,one_mul,one_mul,
          sub_self,mul_zero,add_zero]
  have one : 1≤∑ j,Y j/(L+2*Y j) := by
    calc
      _ = ∑ i,w i*1 := by simp [w1]
      _ ≤ ∑ i,w i*(∑ j,V i j/(L+2*V i j)) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (test i) (w0 i))
      _ = ∑ j,∑ i,w i*(V i j/(L+2*V i j)) := by simp only [mul_sum]; exact sum_comm
      _ ≤ _ := sum_le_sum (fun j _ => tangent j)
  by_contra! h
  have e (j : Fin g) : Y j/(L+2*Y j)<Y j/(z+2*Y j) :=
    div_lt_div_of_pos_left (y0 j) (add_pos zp (mul_pos (by norm_num) (y0 j)))
      (by linarith only [h])
  let j : Fin g := ⟨0,gn⟩
  have strict := sum_lt_sum (fun j _ => (e j).le) ⟨j,mem_univ j,e j⟩
  exact (not_lt_of_ge (rY ▸ one)) strict

/-- Exact flat-prefix composition determines a lower bound for the
terminal occupancy root. The minimum tested root is the last one by
the verified integer-residue inequalities. -/
theorem terminal_occupancy_lower {m : ℕ} (w : Fin (m+1)→ℝ)
    (V : Fin (m+1)→Fin 3→ℝ) (Y : Fin 3→ℝ) (z : ℝ)
    (w0 : ∀ i,0≤w i) (w1 : ∑ i,w i=1)
    (v0 : ∀ i j,0<V i j) (y0 : ∀ j,0<Y j)
    (average : ∀ j,Y j=∑ i,w i*V i j) (zp : 0<z)
    (rY : ∑ j,Y j/(z+2*Y j)=1)
    (flat : ∀ i,0<normalizedPrefix i.val ∧
      ∑ j,V i j/(normalizedPrefix i.val+2*V i j)=1) :
    normalizedPrefix m≤z := by
  have lp := (flat (Fin.last m)).1
  change 0<normalizedPrefix m at lp
  apply terminal_root_barycenter_lower w V Y z (normalizedPrefix m) w0 w1
    (fun i j => (v0 i j).le) y0 (by decide) average zp lp rY
  intro i
  have hn : normalizedPrefix m≤normalizedPrefix i.val := normalizedPrefix_strictAnti.antitone
    (show i.val≤m by omega)
  rw [←(flat i).2]
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_left (v0 i j).le
    (add_pos lp (mul_pos (by norm_num) (v0 i j))) (by linarith only [hn])

#print axioms terminal_occupancy_lower
end VolumePaper.PairEnd
