import VolumePaper.PairEndDirectReserves

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped BigOperators Classical Topology
noncomputable section

/-- On the large-head range, equality at first order forces both spectral
conditions and equality at second order forces both rescaled conditions. -/
theorem direct_large_rigidity {m : ℕ → ℕ} (v : ∀j,Fin (2+(m j+1)) → ℝ)
    (vp : ∀j i,0<v j i) (order : ∀j,Antitone (v j))
    (large : ∀ᶠ j in atTop, 54*S₂ (v j)≤v j ((Fin.last 1).castAdd (m j+1))) :
    let M := fun j => (m j:ℝ)+1
    let A := fun j => v j ((0 : Fin (m j+1)).natAdd 2)/S₂ (v j)
    let H := fun j => S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1))
    (Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) →
      Tendsto A atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0)) ∧
    (Tendsto M atTop atTop → Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) atTop (𝓝 0) →
      Tendsto (fun j => M j*A j) atTop (𝓝 1) ∧ Tendsto (fun j => M j*H j) atTop (𝓝 0)) := by
  let M := fun j => (m j:ℝ)+1
  let A := fun j => v j ((0 : Fin (m j+1)).natAdd 2)/S₂ (v j)
  let H := fun j => S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1))
  let D := fun j => 3*(rho (v j) 2-7/9)
  have mp j : 0<M j := by dsimp [M]; positivity
  have mass j : S₂ (v j)=∑i : Fin (m j+1),v j (i.natAdd 2) := by
    rw [direct_tail_sum (Nat.le_add_right _ _),sum_beyond_initial]
  have sp j : 0<S₂ (v j) := (mass j) ▸ sum_pos (fun i _ => vp j _) univ_nonempty
  have ap j : 0<A j := div_pos (vp j _) (sp j)
  have hp j : 0<H j := div_pos (sp j) (vp j _)
  have am j : 1≤M j*A j := by
    simp only [A,←mul_div_assoc,le_div_iff₀ (sp j),one_mul]
    rw [mass j]
    calc
      _ ≤ ∑_ : Fin (m j+1),v j ((0 : Fin (m j+1)).natAdd 2) :=
        sum_le_sum (fun i _ => order j (by change 2+0≤2+i.val; omega))
      _ = _ := by simp [M]
  have both : ∀ᶠ j in atTop, A j/6+H j/40≤D j ∧ A j*(2/3-8*A j-6*H j)+H j/40≤D j :=
    large.mono (fun j h => large_pair_ratio_reserves (v j) (vp j) (order j) h)
  have first (d : Tendsto D atTop (𝓝 0)) : Tendsto A atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0) := by
    constructor
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun j => 6*D j) atTop (𝓝 0) by simpa using d.const_mul 6)
        (Eventually.of_forall (fun j => (ap j).le))
      filter_upwards [both] with j hj
      linarith only [hj.1,hp j]
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun j => 40*D j) atTop (𝓝 0) by simpa using d.const_mul 40)
        (Eventually.of_forall (fun j => (hp j).le))
      filter_upwards [both] with j hj
      linarith only [hj.1,ap j]
  constructor
  · intro h
    apply first
    simpa [D] using (h.sub_const (7/9:ℝ)).const_mul 3
  intro grow opt
  have md : Tendsto (fun j => M j*D j) atTop (𝓝 (2/3)) := by
    have ex : Tendsto (fun j => 3*(M j*(rho (v j) 2-(7/9+2/(9*M j))))+2/3) atTop (𝓝 (2/3)) := by
      convert (opt.const_mul 3).add_const (2/3:ℝ) using 1 <;> norm_num
    apply ex.congr
    intro j
    dsimp [D]
    field_simp [(mp j).ne']; ring
  have dl : Tendsto D atTop (𝓝 0) := (md.div_atTop grow).congr
    (fun j => mul_div_cancel_left₀ _ (mp j).ne')
  obtain ⟨al,hl⟩ := first dl
  have four : ∀ᶠ j in atTop,M j*A j≤6 := by
    filter_upwards [both,md.eventually_lt_const (show (2/3:ℝ)<1 by norm_num)] with j h h1
    have hh : A j≤6*D j := by linarith only [h.1,hp j]
    nlinarith only [mul_le_mul_of_nonneg_left hh (mp j).le,h1]
  have err : Tendsto (fun j => M j*A j*(8*A j+6*H j)) atTop (𝓝 0) := by
    have upper : Tendsto (fun j => 6*(8*A j+6*H j)) atTop (𝓝 0) := by
      simpa using ((al.const_mul 8).add (hl.const_mul 6)).const_mul 6
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (Eventually.of_forall (fun j => by have := ap j; have := hp j; have := mp j; positivity))
    filter_upwards [four] with j h
    exact mul_le_mul_of_nonneg_right h (by have := ap j; have := hp j; positivity)
  let E := fun j => M j*D j-2/3+M j*A j*(8*A j+6*H j)
  have el : Tendsto E atTop (𝓝 0) := by simpa [E] using (md.sub_const (2/3:ℝ)).add err
  have cert : ∀ᶠ j in atTop, (2/3)*(M j*A j-1)+M j*H j/40≤E j := by
    filter_upwards [both] with j h
    dsimp [E]
    nlinarith only [mul_le_mul_of_nonneg_left h.2 (mp j).le]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun j => (3/2)*E j+1) atTop (𝓝 1) by simpa using (el.const_mul (3/2:ℝ)).add_const 1)
      (Eventually.of_forall am)
    filter_upwards [cert] with j h
    linarith only [h,mul_pos (mp j) (hp j)]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun j => 40*E j) atTop (𝓝 0) by simpa using el.const_mul 40)
      (Eventually.of_forall (fun j => mul_nonneg (mp j).le (hp j).le))
    filter_upwards [cert] with j h
    linarith only [h,am j]

end
end VolumePaper.PairEnd

