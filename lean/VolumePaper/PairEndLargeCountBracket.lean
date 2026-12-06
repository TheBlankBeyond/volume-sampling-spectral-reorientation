import VolumePaper.PairEndDirectTerminalBracket
import VolumePaper.PairEndThreeTheorem
import VolumePaper.FixedEndPairFortyFive

namespace VolumePaper.PairEnd
open Filter Finset VolumePaper.Model VolumePaper.FixedEnd VolumePaper.FixedEnd.PairLocal
open scoped Topology BigOperators Asymptotics
noncomputable section

theorem occupancyRoot_div {u v t : ℝ} (tp : 0<t) :
    occupancyRoot (u/t) (v/t)=occupancyRoot u v/t := by
  have eq : (v/t)^2+8*(u/t)*(v/t)=(v^2+8*u*v)/t^2 := by
    field_simp [tp.ne'] <;> ring
  unfold occupancyRoot
  rw [eq,Real.sqrt_div' _ (sq_nonneg t),Real.sqrt_sq tp.le]
  ring

theorem prefix_flat_balanced (r : ℕ) :
    normalizedPrefix r =
      ((r+3:ℕ):ℝ)*occupancyRoot
        ((doubleCount (r+3):ℝ)/((r+3:ℕ):ℝ))
        ((singletonCount (r+3):ℝ)/((r+3:ℕ):ℝ))/((r+1:ℕ):ℝ) := by
  rw [occupancyRoot_div (by positivity),mul_div_cancel₀ _ (by positivity)]
  have eq : (r+3)/3=r/3+1 := by omega
  have eq' : (r+3)%3=r%3 := by omega
  have h0 : 0<((r+1:ℕ):ℝ) := by positivity
  let h : ℝ := (r/3:ℕ)+1
  have hpos : 0<h := by dsimp [h]; positivity
  have same : occupancyRoot h h=h := by
    unfold occupancyRoot
    rw [show h^2+8*h*h=(3*h)^2 by ring,Real.sqrt_sq (by positivity)]
    ring
  have rn : (r:ℝ)=3*(r/3:ℕ)+((r%3:ℕ):ℝ) := by exact_mod_cast (show r=3*(r/3)+r%3 by omega)
  rcases (show r%3=0 ∨ r%3=1 ∨ r%3=2 by omega) with e|e|e
  · simp only [normalizedPrefix,doubleCount,singletonCount,eq,eq',e,if_pos rfl,
      show (0:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,if_false,add_zero,
      Nat.cast_add,Nat.cast_one,if_true]
    change h/(3*h-2)=occupancyRoot h h/((r:ℝ)+1)
    rw [same]
    congr 1
    dsimp [h]
    simp [e] at rn
    linarith only [rn]
  · simp only [normalizedPrefix,doubleCount,singletonCount,eq,eq',e,if_pos rfl,
      show (1:ℕ)≠0 by decide,show (1:ℕ)≠2 by decide,if_false,add_zero,
      Nat.cast_add,Nat.cast_one,if_true]
    change occupancyRoot h (h+1)/(3*h-1)=occupancyRoot h (h+1)/((r:ℝ)+1)
    congr 1
    dsimp [h]
    simp [e] at rn
    linarith only [rn]
  · simp only [normalizedPrefix,doubleCount,singletonCount,eq,eq',e,if_pos rfl,
      show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,if_false,add_zero,
      Nat.cast_add,Nat.cast_one,if_true]
    change occupancyRoot (h+1) h/(3*h)=occupancyRoot (h+1) h/((r:ℝ)+1)
    congr 1
    dsimp [h]
    simp [e] at rn
    linarith only [rn]

theorem prefix_flat_balanced_value (r : ℕ) :
    (2+normalizedPrefix r)/3=
      (((r+3:ℕ):ℝ)-4+((r+3:ℕ):ℝ)*balancedFrameRoot (r+3))/(3*(((r+3:ℕ):ℝ)-2)) := by
  rw [prefix_flat_balanced,balancedFrameRoot]
  push_cast
  have den : (r:ℝ)+1≠0 := by positivity
  rw [show (r:ℝ)+3-2=(r:ℝ)+1 by ring]
  field_simp [den] <;> ring

theorem largeCount_prefix_small {r : ℕ} (hr : 22≤r+1) :
    (2+normalizedPrefix r)/3 < 9/11 := by
  have h := normalizedPrefix_strictAnti.antitone (show 21≤r by omega)
  rw [show normalizedPrefix 21=(4:ℝ)/11 by norm_num [normalizedPrefix]] at h
  linarith only [h]

theorem largeCount_exact_compact_transfer
    {M : ℕ} (m22 : 22≤M)
    (compact : ∀ {m : ℕ},M≤m+2 → ∀(v : Fin (2+(m+2))→ℝ),
      (∀i,0<v i) → Antitone v → (∑j : Fin (m+2),v (j.natAdd 2))=1 →
      1/10≤v ((1:Fin 2).castAdd (m+2)) ∧ v ((1:Fin 2).castAdd (m+2))≤54 →
      7/9+2/(9*((m+2:ℕ):ℝ))<rho v 2)
    {r : ℕ} (rn : M≤r+1) (v : Fin (2+(r+1))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) :
    (2+normalizedPrefix r)/3<rho v 2 := by
  have rn22 := m22.trans rn
  by_cases small : 10*v ((1:Fin 2).castAdd (r+1))≤∑j : Fin (r+1),v (j.natAdd 2)
  · exact (largeCount_prefix_small rn22).trans_le (pair_small_head_in_order v vp ord small)
  by_cases large : 54*(∑j : Fin (r+1),v (j.natAdd 2))≤v ((Fin.last 1).castAdd (r+1))
  · exact terminal_original_exact_floor rn22 v vp ord large
  cases r with
  | zero => omega
  | succ m =>
    let S := ∑j : Fin (m+2),v (j.natAdd 2)
    let w i := v i/S
    have sp : 0<S := sum_pos (fun j _ => vp _) univ_nonempty
    have wp i : 0<w i := div_pos (vp i) sp
    have wo : Antitone w := fun i j h => div_le_div_of_nonneg_right (ord h) sp.le
    have one : ∑j : Fin (m+2),w (j.natAdd 2)=1 := by
      change (∑j : Fin (m+2),v (j.natAdd 2)/S)=1
      rw [←sum_div]; exact div_self sp.ne'
    have h1 : 1/10≤w ((1:Fin 2).castAdd (m+2)) :=
      (le_div_iff₀ sp).mpr (by
        have hh := lt_of_not_ge small
        change S<10*v ((1:Fin 2).castAdd (m+2)) at hh
        linarith only [hh])
    have h2 : w ((1:Fin 2).castAdd (m+2))≤54 :=
      (div_le_iff₀ sp).mpr (lt_of_not_ge large).le
    have q : rho w 2=rho v 2 := by
      simpa only [w,div_eq_inv_mul] using physical_rho_scale (by omega : 2≤2+(m+2)) v vp S⁻¹ (inv_pos.mpr sp)
    refine lt_of_le_of_lt ?_ ((compact rn w wp wo one ⟨h1,h2⟩).trans_eq q)
    rw [prefix_flat_balanced]
    have top := (balanced_frame_deficit (n:=m+1+3) (by omega)).1
    let R := occupancyRoot
      ((doubleCount (m+1+3):ℝ)/((m+1+3:ℕ):ℝ))
      ((singletonCount (m+1+3):ℝ)/((m+1+3:ℕ):ℝ))
    change 0≤1/3-R at top
    have cnt : (m+1+1:ℕ)=m+2 := by omega
    change (2+((m+1+3:ℕ):ℝ)*R/((m+1+1:ℕ):ℝ))/3≤7/9+2/(9*((m+2:ℕ):ℝ))
    rw [cnt]
    have p : 0<((m+2:ℕ):ℝ) := by positivity
    have cap := mul_le_mul_of_nonneg_left (show R≤1/3 by linarith only [top])
      (show 0≤((m+1+3:ℕ):ℝ) by positivity)
    calc
      _ ≤ (2+((m+1+3:ℕ):ℝ)*(1/3)/((m+2:ℕ):ℝ))/3 := by gcongr
      _ = _ := by push_cast; field_simp [show (m:ℝ)+2≠0 by positivity]; ring

def CompactLargeLower : Prop :=
  ∀ {m : ℕ},22≤m+2 → ∀(v : Fin (2+(m+2))→ℝ),
    (∀i,0<v i) → Antitone v → (∑j : Fin (m+2),v (j.natAdd 2))=1 →
    1/10≤v ((1:Fin 2).castAdd (m+2)) ∧ v ((1:Fin 2).castAdd (m+2))≤54 →
    7/9+2/(9*((m+2:ℕ):ℝ))<rho v 2

theorem largeCount_physical_exact_lower (compact : CompactLargeLower) {n : ℕ} (hn : 24≤n)
    (v : Fin n→ℝ) (vp : ∀i,0<v i) :
    ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))<rho v 2 := by
  obtain ⟨r,rfl⟩ : ∃ r,n=r+3 := ⟨n-3,by omega⟩
  let e : 2+(r+1)=r+3 := by omega
  let w := v ∘ Fin.cast e
  let σ := Tuple.sort (fun i => -w i)
  have sorted : Antitone (fun i => w (σ i)) := fun i j h =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w i) h)
  rw [←prefix_flat_balanced_value]
  exact (largeCount_exact_compact_transfer le_rfl compact (by omega) _ (fun _ => vp _) sorted).trans_eq
    ((rho_permute w σ 2).trans (pair_dimension_cast e v 2))

theorem largeCount_rounded_bracket (compact : CompactLargeLower) {n : ℕ} (hn : 24≤n) :
    7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2 := by
  obtain ⟨r,rfl⟩ : ∃ r,n=r+3 := ⟨n-3,by omega⟩
  have cnt : (r+3)-2=r+1 := by omega
  have p : (roundedTailCount (r+1):ℝ)≠0 := by
    exact_mod_cast (show roundedTailCount (r+1)≠0 by have H := (rounded_tail_count_bounds (by omega : 1≤r+1)).1; omega)
  have e : 2/(3*(roundedTailCount (r+1):ℝ))=3*(2/(9*(roundedTailCount (r+1):ℝ))) := by
    field_simp [p] <;> ring
  apply physical_C_lower_of_ordered (by omega)
  intro v vp _
  have h := largeCount_physical_exact_lower compact hn v vp
  rw [←prefix_flat_balanced_value] at h
  rw [cnt]
  linarith only [h,e,normalizedPrefix_rounded_lower r]

theorem largeCount_second_order (compact : CompactLargeLower) :
    (fun n : ℕ => C n 2-(7/9+2/(9*((n:ℝ)-2)))) =O[atTop] (fun n : ℕ => ((n:ℝ)-2)⁻¹^2) := by
  apply Asymptotics.IsBigO.of_bound (4/9)
  filter_upwards [eventually_ge_atTop 24] with n h
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (((n:ℝ)-2)⁻¹))]
  exact (exact_rounded_bracket_error (by omega) (largeCount_rounded_bracket compact h)).trans_eq
    (by rw [inv_pow,div_eq_mul_inv,mul_inv]; ring)

theorem conditional_fortyfive_exact (compact : CompactLargeLower) {n : ℕ} (hn : 45≤n) :
    let d := ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))
    C n 2=d ∧
    (∀ v : Fin n→ℝ,(∀i,0<v i) → d<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 d) := by
  dsimp only
  obtain ⟨lim,up⟩ := fortyfive_direct_matched hn
  have low := largeCount_physical_exact_lower compact (by omega : 24≤n)
  exact ⟨le_antisymm up (physical_C_lower_of_ordered (by omega) _ (fun v vp _ => (low v vp).le)),
    low,lim⟩

#print axioms conditional_fortyfive_exact
#print axioms largeCount_second_order

theorem compact_149_exact {m : ℕ} (hm : 149≤m+2) (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑j : Fin (m+2),v (j.natAdd 2)=1)
    (h : 1/10≤v ((1:Fin 2).castAdd (m+2)) ∧ v ((1:Fin 2).castAdd (m+2))≤54) :
    7/9+2/(9*((m+2:ℕ):ℝ))<rho v 2 := by
  have hm' : (149:ℝ)≤((m+2:ℕ):ℝ) := by exact_mod_cast hm
  have gain : 2/(9*((m+2:ℕ):ℝ))<(3:ℝ)/2000 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith only [hm'])
  refine (add_lt_add_right gain (7/9)).trans_le ?_
  exact DirectCover.compact_physical_direct_gap v vp ord mass h

theorem largeCount_149_sorted {r : ℕ} (rn : 149≤r+1)
    (v : Fin (2+(r+1))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) :
    (2+normalizedPrefix r)/3<rho v 2 :=
  largeCount_exact_compact_transfer (show 22≤149 by decide) compact_149_exact rn v vp ord

theorem rounded_bracket_from_151 {n : ℕ} (hn : 151≤n) :
    7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2 := by
  obtain ⟨r,rfl⟩ : ∃ r,n=r+3 := ⟨n-3,by omega⟩
  have cnt : (r+3)-2=r+1 := by omega
  apply physical_C_lower_of_ordered (by omega)
  intro v vp ord
  let e : 2+(r+1)=r+3 := by omega
  let w := v ∘ Fin.cast e
  have h := (largeCount_149_sorted (by omega) w (fun _ => vp _) (fun _ _ k => ord k)).trans_eq
    (pair_dimension_cast e v 2)
  rw [cnt]
  have p : (roundedTailCount (r+1):ℝ)≠0 := by
    exact_mod_cast (show roundedTailCount (r+1)≠0 by have H := (rounded_tail_count_bounds (by omega : 1≤r+1)).1; omega)
  have q : 2/(3*(roundedTailCount (r+1):ℝ))=3*(2/(9*(roundedTailCount (r+1):ℝ))) := by
    field_simp [p] <;> ring
  linarith only [h,q,normalizedPrefix_rounded_lower r]

theorem physical_direct_second_order_infimum :
    (fun n : ℕ => C n 2-(7/9+2/(9*((n:ℝ)-2)))) =O[atTop] (fun n : ℕ => ((n:ℝ)-2)⁻¹^2) := by
  apply Asymptotics.IsBigO.of_bound (4/9)
  filter_upwards [eventually_ge_atTop 151] with n h
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (((n:ℝ)-2)⁻¹))]
  exact (exact_rounded_bracket_error (by omega) (rounded_bracket_from_151 h)).trans_eq
    (by rw [inv_pow,div_eq_mul_inv,mul_inv]; ring)

theorem physical_direct_exact_from_151 {n : ℕ} (hn : 151≤n) :
    let d := ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))
    C n 2=d ∧
    (∀ v : Fin n→ℝ,(∀i,0<v i) → d<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 d) := by
  dsimp only
  obtain ⟨lim,up⟩ := fortyfive_direct_matched (by omega : 45≤n)
  have strict (v : Fin n→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) :
      ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))<rho v 2 := by
    obtain ⟨r,rfl⟩ : ∃ r,n=r+3 := ⟨n-3,by omega⟩
    let e : 2+(r+1)=r+3 := by omega
    let w := v ∘ Fin.cast e
    rw [←prefix_flat_balanced_value]
    exact (largeCount_149_sorted (by omega) w (fun _ => vp _) (fun _ _ k => ord k)).trans_eq
      (pair_dimension_cast e v 2)
  refine ⟨le_antisymm up (physical_C_lower_of_ordered (by omega) _ ?_),?_,lim⟩
  · exact fun v vp ord => (strict v vp ord).le
  · intro v vp
    let σ := Tuple.sort (fun i => -v i)
    have sorted : Antitone (fun i => v (σ i)) := fun i j h =>
      neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v i) h)
    exact (strict _ (fun i => vp _) sorted).trans_eq (rho_permute v σ 2)

#print axioms physical_direct_second_order_infimum
#print axioms physical_direct_exact_from_151

end
end VolumePaper.PairEnd
