import VolumePaper.MultiEndAdjustableSuffix

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- The small-count scale controls the whole weighted tail by one
admissible Gaussian prefix and the scaled game budget. Thin omissions use
their whole tail; at the other aspects the remaining mass is charged via
the physical direct ridge. -/
theorem bounded_mass_prefix_cover {A M : ℝ} (ap : 0<A) (mp : 0<M) :
    ∃d : ℕ,∀ k m : ℕ,d≤min k m →
    ∀v : Fin (k+m)→ℝ,(∀j,0<v j) → Antitone v → elementary v (k+1)=elementary v k →
    x v k/(k:ℝ)≤A/Real.sqrt (min k m:ℕ) → tailWeight v≤M →
    ∃(r : ℕ)(rm : r≤m),16*r≤k ∧
      tailWeight v≤3*(∑j : Fin r,v ((j.castLE rm).natAdd k)/(1+v ((j.castLE rm).natAdd k)))+
        41943040*(x v k/k)*Real.sqrt (min k m:ℕ) := by
  let L := 1+16*A
  have lp : 0<L := by dsimp only [L]; positivity
  have one : 1≤L := by dsimp only [L]; linarith
  let D := 81920+2*L*M
  have dn : 0<D := by dsimp only [D]; positivity
  obtain ⟨d,large⟩ := exists_nat_gt (D^2+2048)
  refine ⟨d,?_⟩
  intro k m cut v vp hs norm budget bounded
  let b := min k m
  have bd : d≤b := cut
  have br : (d:ℝ)≤b := by exact_mod_cast bd
  have enough : 2048≤b := by
    exact_mod_cast (show (2048:ℝ)≤b by linarith only [large,br,sq_nonneg D])
  have bk : b≤k := min_le_left _ _
  have bm : b≤m := min_le_right _ _
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have sn := Real.sqrt_pos.mpr bp
  have sq := Real.sq_sqrt bp.le
  have s1 : 1≤Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤b by omega))
  have big : D≤Real.sqrt (b:ℝ) := by
    apply (Real.le_sqrt (by positivity) bp.le).mpr
    linarith only [large,br]
  let W := tailWeight v
  let H := x v k
  let q := H/(k:ℝ)
  have hn : 0≤H := universal_x_nonnegative (by omega) v vp
  have qn : 0≤q := div_nonneg hn kp.le
  have nn := (tail_weight_comparison (by omega) v vp hs).1.le
  change W≤M at bounded
  have cap : q*Real.sqrt b≤A := (le_div_iff₀ sn).mp budget
  by_cases thin : 16*m≤k
  · refine ⟨m,le_rfl,thin,?_⟩
    change W≤3*W+41943040*q*Real.sqrt b
    nlinarith only [nn,show 0≤41943040*q*Real.sqrt b by positivity]
  · let p := k/32
    let t := k/256
    have rank : 4≤t := by dsimp [t]; omega
    have pfit : 16*p≤k := by dsimp [p]; omega
    have sep : 7*t≤p := by dsimp [t,p]; omega
    have room : p+3*t+1≤m := by dsimp [p,t]; omega
    have sr : 0<t := by omega
    have tp : 0<(t:ℝ) := by exact_mod_cast sr
    have tb : t≤b := by dsimp [b,t]; omega
    have kk : k≤512*t := by dsimp [t]; omega
    have kb : k≤16*b := by dsimp [b]; omega
    have kk' : (k:ℝ)≤512*t := by exact_mod_cast kk
    have kb' : (k:ℝ)≤16*b := by exact_mod_cast kb
    have t1 : 2*t≤k := by dsimp [t]; omega
    have HH : H=q*k := (div_mul_cancel₀ _ kp.ne').symm
    have boundH : H≤16*A*Real.sqrt b := by
      rw [HH]
      calc q*k ≤ q*(16*b) := mul_le_mul_of_nonneg_left kb' qn
           _ = 16*(q*Real.sqrt b)*Real.sqrt b := by nlinarith only [congrArg (fun z : ℝ => q*z) sq]
           _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right cap sn.le]
    let h := ⌈3*Real.sqrt (2*t:ℕ)⌉₊
    have size : 3*Real.sqrt (2*t:ℕ)≤h := Nat.le_ceil _
    have hp : 0<h := by
      have e : 0<Real.sqrt ((2*t:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
      exact_mod_cast (show (0:ℝ)<h by linarith only [size,e])
    have root : Real.sqrt ((2*t:ℕ):ℝ)≤2*Real.sqrt (b:ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · have tbr : (t:ℝ)≤b := by exact_mod_cast tb
        push_cast
        nlinarith only [sq,tbr,bp]
    have hb : (h:ℝ)≤7*Real.sqrt b := by
      have ceil := Nat.ceil_lt_add_one (show 0≤3*Real.sqrt ((2*t:ℕ):ℝ) by positivity)
      change (h:ℝ)<3*Real.sqrt ((2*t:ℕ):ℝ)+1 at ceil
      linarith only [ceil,root,s1]
    have LW : 2*L*W≤Real.sqrt (b:ℝ) := by
      have mul := mul_le_mul_of_nonneg_left bounded (show 0≤2*L by positivity)
      dsimp only [D] at big
      linarith only [mul,big]
    have HL : H/L≤Real.sqrt b := by
      apply (div_le_iff₀ lp).mpr
      dsimp only [L]
      linarith only [boundH,sn]
    have Hl : 0≤H/L := div_nonneg hn lp.le
    have total : 2*L*W+h+2*(H/L)≤10*Real.sqrt b := by linarith only [LW,hb,HL]
    have base : 81920≤Real.sqrt (b:ℝ) := by dsimp only [D] at big; linarith only [big,mul_nonneg lp.le mp.le]
    have bsize : 81920*Real.sqrt b≤b := by
      simpa only [←pow_two,sq] using mul_le_mul_of_nonneg_right base sn.le
    have btr : (b:ℝ)≤512*t := by exact_mod_cast bk.trans kk
    have small : 8*(2*L*W+H/L+h)≤t := by linarith only [bsize,btr,total,Hl,sn]
    have pc : 2*W≤p := by
      have pt : (t:ℝ)≤p := by exact_mod_cast (show t≤p by omega)
      have stronger := mul_le_mul_of_nonneg_right one nn
      change 1*W≤L*W at stronger
      have lw : 0≤L*W := mul_nonneg lp.le nn
      linarith only [pt,small,stronger,lw,Hl,(Nat.cast_nonneg h : (0:ℝ)≤h)]
    obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le room
    have shape : m=p+(3*t+(1+u)) := by omega
    clear eu
    subst m
    have ridge := adjustable_suffix_budget rank (by omega : 0<1+u) sep t1 hp size v vp hs norm one pc small
    let P := ∑j : Fin p,v ((j.castAdd (3*t+(1+u))).natAdd k)/(1+v ((j.castAdd (3*t+(1+u))).natAdd k))
    change (W-3*P)*(t:ℝ)≤8192*H*(2*L*W+h+2*(H/L)) at ridge
    have cost := ridge.trans (mul_le_mul_of_nonneg_left total (show 0≤8192*H by positivity))
    have main : (W-3*P)*(t:ℝ)≤(41943040*q*Real.sqrt b)*t := by
      apply cost.trans
      rw [HH]
      have upper := mul_le_mul_of_nonneg_left kk' (show 0≤8192*q*(10*Real.sqrt b) by positivity)
      linarith only [upper]
    refine ⟨p,by omega,pfit,?_⟩
    change W≤3*P+41943040*q*Real.sqrt b
    linarith only [le_of_mul_le_mul_right main tp]

#print axioms bounded_mass_prefix_cover
end VolumePaper.MultiEnd
