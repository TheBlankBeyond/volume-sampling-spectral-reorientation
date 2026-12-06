import VolumePaper.MultiEndDirectFiniteScales

namespace VolumePaper.MultiEnd
open Finset Filter
open scoped BigOperators Topology

/-- The mass of the largest p tail eigenvalues is at least their
proportional share. This includes the boundary case p = 0. -/
theorem sorted_tail_prefix_average {p q : ℕ} (size : 0<p+q)
    (w : Fin (p+q)→ℝ) (order : Antitone w) :
    ((p:ℝ)/(p+q:ℝ))*(∑i,w i)≤∑i : Fin p,w (i.castAdd q) := by
  let u (i : Fin p) := w (i.castAdd q)
  let v (i : Fin q) := w (i.natAdd p)
  have pair (i : Fin p) (j : Fin q) : v j≤u i :=
    order (show i.castAdd q≤j.natAdd p by change i.val≤p+j.val;omega)
  have cmp : (∑j : Fin q,∑i : Fin p,v j)≤∑j : Fin q,∑i : Fin p,u i :=
    sum_le_sum (fun j _=>sum_le_sum (fun i _=>pair i j))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at cmp
  have c : 0<(p+q:ℝ) := by
    have t : 0<((p+q:ℕ):ℝ) := Nat.cast_pos.mpr size
    simpa only [Nat.cast_add] using t
  rw [Fin.sum_univ_add]
  change (p:ℝ)/(p+q:ℝ)*((∑i,u i)+(∑i,v i))≤∑i,u i
  rw [div_mul_eq_mul_div,(div_le_iff₀ c)]
  nlinarith only [cmp]

/-- Discarding the last t clipped positive observations loses at most t
times the clipping bound. The prefix and the total remain actual row sets. -/
theorem clipped_tail_discard {p t : ℕ} (w : Fin (p+t)→ℝ) {L : ℝ}
    (bound : ∀i,w i≤L) : (∑i,w i)-(t:ℝ)*L≤∑i : Fin p,w (i.castAdd t) := by
  have e := sum_le_sum (s:=(univ : Finset (Fin t))) (fun (i : Fin t) _=>bound (i.natAdd p))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  rw [Fin.sum_univ_add]
  linarith only [e]

theorem discarded_clipped_mass_vanishes {k t : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {C : ℝ} (C0 : 0≤C) (h : ℕ) (tbound : ∀ᶠ i in atTop,t i<h) :
    Tendsto (fun i=>(t i:ℝ)*(C/(k i:ℝ))) atTop (𝓝 0) := by
  have top : Tendsto (fun i=>(h:ℝ)*C/(k i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp kg)
  apply squeeze_zero' _ _ top
  · exact Eventually.of_forall (fun _=>by positivity)
  · filter_upwards [tbound] with i ti
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ti.le) (by positivity)

theorem finite_bridge_prefactor {k m r N : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {X g : ℝ} (X2 : 2≤X) (g1 : 1<g)
    (asp : Tendsto (fun i=>((k i+m i:ℕ):ℝ)/(k i:ℝ)) atTop (𝓝 X))
    (r1 : Tendsto (fun i=>(r i:ℝ)/(k i:ℝ)) atTop (𝓝 1))
    (n1 : Tendsto (fun i=>(N i:ℝ)/(k i:ℝ)) atTop (𝓝 g))
    (leg : ∀ᶠ i in atTop,r i≤N i) :
    Tendsto (fun i=>1+((N i-r i:ℕ):ℝ)/((g-1)*(m i:ℝ))) atTop (𝓝 (X/(X-1))) := by
  have gap : Tendsto (fun i=>((N i-r i:ℕ):ℝ)/(k i:ℝ)) atTop (𝓝 (g-1)) := by
    apply (n1.sub r1).congr'
    filter_upwards [leg] with i h
    rw [Nat.cast_sub h,sub_div]
  have tail : Tendsto (fun i=>(m i:ℝ)/(k i:ℝ)) atTop (𝓝 (X-1)) := by
    apply (asp.sub (tendsto_const_nhds (x:=(1:ℝ)))).congr'
    filter_upwards [kg.eventually_gt_atTop 0] with i p
    have pn : 0<(k i:ℝ) := Nat.cast_pos.mpr p
    rw [Nat.cast_add,add_div,div_self pn.ne',add_comm,add_sub_cancel_right]
  have gp := sub_pos.mpr g1
  have xp : 0<X-1 := by linarith
  have ratio := gap.div (tail.const_mul (g-1)) (mul_ne_zero gp.ne' xp.ne')
  have changeLimit : 1+(g-1)/((g-1)*(X-1))=X/(X-1) := by
    field_simp [gp.ne',xp.ne'] <;> ring
  rw [←changeLimit]
  apply ((tendsto_const_nhds (x:=(1:ℝ))).add ratio).congr'
  filter_upwards [kg.eventually_gt_atTop 0] with i p
  have pn : 0<(k i:ℝ) := Nat.cast_pos.mpr p
  change 1+(((N i-r i:ℕ):ℝ)/(k i:ℝ))/((g-1)*((m i:ℝ)/(k i:ℝ)))=_
  rw [←mul_div_assoc,div_div_div_cancel_right₀ pn.ne']

#print axioms sorted_tail_prefix_average
#print axioms clipped_tail_discard
#print axioms finite_bridge_prefactor

theorem finite_direct_row_prefactor {k m r : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {X : ℝ} (X2 : 2≤X)
    (asp : Tendsto (fun i=>((k i+m i:ℕ):ℝ)/(k i:ℝ)) atTop (𝓝 X))
    (r1 : Tendsto (fun i=>(r i:ℝ)/(k i:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun i=>1+(r i:ℝ)/(m i:ℝ)) atTop (𝓝 (X/(X-1))) := by
  have tail : Tendsto (fun i=>(m i:ℝ)/(k i:ℝ)) atTop (𝓝 (X-1)) := by
    apply (asp.sub (tendsto_const_nhds (x:=(1:ℝ)))).congr'
    filter_upwards [kg.eventually_gt_atTop 0] with i p
    rw [Nat.cast_add,add_div,div_self (Nat.cast_ne_zero.mpr p.ne'),add_comm,add_sub_cancel_right]
  have xp : 0<X-1 := by linarith
  have changeLimit : 1+1/(X-1)=X/(X-1) := by field_simp [xp.ne'] <;> ring
  rw [←changeLimit]
  apply ((tendsto_const_nhds (x:=(1:ℝ))).add (r1.div tail xp.ne')).congr'
  filter_upwards [kg.eventually_gt_atTop 0] with i p
  change 1+((r i:ℝ)/(k i:ℝ))/((m i:ℝ)/(k i:ℝ))=_
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr p.ne')]

#print axioms finite_direct_row_prefactor
end VolumePaper.MultiEnd
