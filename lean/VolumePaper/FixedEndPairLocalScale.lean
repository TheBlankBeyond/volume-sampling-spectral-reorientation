import VolumePaper.FixedEndPairLocalCore

namespace VolumePaper.FixedEnd.PairLocal
open Matrix VolumePaper.Model VolumePaper.PairTail

/-- Original positive head eigenweights, arbitrary total signal mass s.
The common cross cost is taken on the actual oriented covariance. -/
theorem inverse_head_core {h P u v c s : ℝ} (sp : 0<s) (sum : u+v+c=s)
    (hl : 332/1000≤h) (hh : h≤334/1000) (pl : 332/1000≤P) (ph : P≤334/1000)
    (psum : P+2*h=1) (vl : 49/100≤v/s) (vh : v/s≤51/100)
    (cl : 0≤c) (ch : c/s≤1/100)
    (order : (P≥h → u≤v) ∧ (P<h → v≤u)) :
    ∃ (Q : Square 3) (d V : ℝ),Orthogonal Q ∧ d∈Set.Icc (1/4:ℝ) (5/12) ∧
      |d-1/3|≤|crossEquation (P/h) (v/s) ((u/s)*(c/s)/(v/s)) (1/3)| ∧ 0<V ∧
      let K := orientation ![u,v,c] Q
      (∀ i,K i i=s*(if i=0 then d else (1-d)/2)) ∧
      (∀ i j,i≠j → twoMinor K i j=if i=0 ∨ j=0 then (u*c+v*(s*d))/2 else v*(u+c-s*d)) ∧
      (∀ i j,i≠j → 0<twoMinor K i j ∧ occupancy P h i*K j j+occupancy P h j*K i i=V*twoMinor K i j) ∧
      s*((1+PairEnd.occupancyRoot h P)/2)-3*c≤(u*v+u*c+v*c)*V := by
  have ns : u/s+v/s+c/s=1 := by rw [←add_div,←add_div,sum,div_self sp.ne']
  obtain ⟨Q,d,W,ho,D,dist,wp,diag,minor,cost,merit⟩ :=
    normalized_inverse_head_core hl hh pl ph psum vl vh (div_nonneg cl sp.le) ch ns
      ⟨fun H => div_le_div_of_nonneg_right (order.1 H) sp.le,
        fun H => div_le_div_of_nonneg_right (order.2 H) sp.le⟩
  let L := orientation ![u/s,v/s,c/s] Q
  let K := orientation ![u,v,c] Q
  have spectrum (i : Fin 3) : ![u,v,c] i=s*(![u/s,v/s,c/s] i) := by
    fin_cases i <;> simp [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> field_simp
  have entry (i j : Fin 3) : K i j=s*L i j := by
    dsimp only [K,L]
    rw [pairtail_orient_entry,pairtail_orient_entry,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [spectrum k]
    ring
  have m (i j : Fin 3) : twoMinor K i j=s^2*twoMinor L i j := by
    simp only [twoMinor,entry]
    ring
  refine ⟨Q,d,W/s,ho,D,dist,div_pos wp sp,?_,?_,?_,?_⟩
  · intro i
    change K i i=_
    rw [entry]
    exact congrArg (fun x : ℝ => s*x) (diag i)
  · intro i j ne
    change twoMinor K i j=_
    rw [m,show twoMinor L i j=_ from minor i j ne]
    split_ifs <;> field_simp [sp.ne'] <;> ring
  · intro i j ne
    have ij := cost i j ne
    change 0<twoMinor K i j ∧ occupancy P h i*K j j+occupancy P h j*K i i=(W/s)*twoMinor K i j
    rw [entry,entry,m]
    refine ⟨mul_pos (sq_pos_of_pos sp) ij.1,?_⟩
    have n := congrArg (fun z : ℝ => s*z) ij.2
    change s*(occupancy P h i*L j j+occupancy P h j*L i i)=s*(W*twoMinor L i j) at n
    calc
      _ = s*(occupancy P h i*L j j+occupancy P h j*L i i) := by ring
      _ = s*(W*twoMinor L i j) := n
      _ = _ := by field_simp [sp.ne']
  · have scaled := mul_le_mul_of_nonneg_left merit sp.le
    convert scaled using 1 <;> field_simp [sp.ne'] <;> ring

end VolumePaper.FixedEnd.PairLocal

