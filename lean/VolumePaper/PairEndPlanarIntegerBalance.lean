import VolumePaper.FixedEndPairBalancedRoot
import VolumePaper.PairEndTerminalOccupancyUpper

namespace VolumePaper.PairEnd
open Finset VolumePaper.FixedEnd.PairLocal
open scoped BigOperators
noncomputable section

/-- Exact secant upper bound for the occupancy function on the integer
lattice. Its error is a nonnegative product of consecutive integers. -/
theorem integer_occupancy_secant (z : ℝ) (zp : 0<z) (q a : ℕ) :
    let x : ℝ := a
    let y : ℝ := q
    x/(z+2*x)≤y/(z+2*y)+(x-y)*z/((z+2*y)*(z+2*(y+1))) := by
  let x : ℝ := a
  let y : ℝ := q
  have py : 0<z+2*y := by dsimp [y]; positivity
  have pY : 0<z+2*(y+1) := by dsimp [y]; positivity
  have px : 0<z+2*x := by dsimp [x]; positivity
  have product : 0≤(x-y)*(x-y-1) := by
    by_cases h : a≤q
    · have e : x≤y := by dsimp [x,y]; exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e) (by linarith only [e])
    · have e : y+1≤x := by dsimp [x,y]; exact_mod_cast (show q+1≤a by omega)
      exact mul_nonneg (by linarith only [e]) (by linarith only [e])
  have ident :
      y/(z+2*y)+(x-y)*z/((z+2*y)*(z+2*(y+1)))-x/(z+2*x) =
      2*z*((x-y)*(x-y-1))/((z+2*y)*(z+2*(y+1))*(z+2*x)) := by
    let d := z+2*y
    let e := z+2*(y+1)
    let f := z+2*x
    have dn : d≠0 := py.ne'
    have en : e≠0 := pY.ne'
    have fn : f≠0 := px.ne'
    change y/d+(x-y)*z/(d*e)-x/f=2*z*((x-y)*(x-y-1))/(d*e*f)
    field_simp [dn,en,fn]
    dsimp [d,e,f]
    ring
  exact sub_nonneg.mp (ident ▸ div_nonneg (by positivity) (by positivity))

/-- Among integer group counts of fixed total, the balanced triple
maximizes the occupancy function at each positive argument. -/
theorem integer_balanced_occupancy_max (n : ℕ) (hn : 3≤n)
    (a : Fin 3→ℕ) (a1 : ∑i,a i=n) (z : ℝ) (zp : 0<z) :
    let p := singletonCount n
    let h := doubleCount n
    (∑i,(a i:ℝ)/(z+2*(a i:ℝ)))≤(p:ℝ)/(z+2*(p:ℝ))+2*(h:ℝ)/(z+2*(h:ℝ)) := by
  let q := n/3
  let p := singletonCount n
  let h := doubleCount n
  let f (x : ℕ) : ℝ := (x:ℝ)/(z+2*(x:ℝ))
  let t := z/((z+2*(q:ℝ))*(z+2*((q:ℝ)+1)))
  let L (x : ℕ) : ℝ := f q+((x:ℝ)-(q:ℝ))*t
  have point (x : ℕ) : f x≤L x := by
    simpa only [f,L,t,mul_div_assoc] using integer_occupancy_secant z zp q x
  have same₀ : f q=L q := by simp [L]
  have same₁ : f (q+1)=L (q+1) := by
    dsimp [L,f,t]
    have p1 : 0<z+2*(q:ℝ) := by positivity
    have p2 : 0<z+2*((q:ℝ)+1) := by positivity
    push_cast
    field_simp [p1.ne',p2.ne']
    ring
  have casesP : p=q ∨ p=q+1 := by dsimp [p,singletonCount,q]; split <;> omega
  have casesH : h=q ∨ h=q+1 := by dsimp [h,doubleCount,q]; split <;> omega
  have eqP : f p=L p := casesP.elim (fun e => by simpa only [e] using same₀) (fun e => by simpa only [e] using same₁)
  have eqH : f h=L h := casesH.elim (fun e => by simpa only [e] using same₀) (fun e => by simpa only [e] using same₁)
  have masses : (p:ℝ)+2*(h:ℝ)=(n:ℝ) := by
    exact_mod_cast (balanced_counts n hn).2.2.1
  have cast : ∑i,(a i:ℝ)=(n:ℝ) := by exact_mod_cast a1
  have s : (∑i,L (a i))=L p+2*L h := by
    simp only [L,sum_add_distrib,←sum_mul,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,cast]
    norm_num
    nlinarith only [congrArg (t*·) masses]
  change ∑i,f (a i)≤f p+2*(h:ℝ)/(z+2*(h:ℝ))
  rw [show 2*(h:ℝ)/(z+2*(h:ℝ))=2*f h by dsimp [f]; ring,eqP,eqH,←s]
  exact sum_le_sum (fun i _ => point (a i))

theorem normalized_balanced_occupancy_root (n : ℕ) (hn : 3≤n)
    (a : Fin 3→ℕ) (a1 : ∑i,a i=n) :
    let p := fun i => (a i:ℝ)/(n:ℝ)
    let c := 1+occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))
    1<c ∧ c≤4/3 ∧ (∑i,p i/(c-1+2*p i))≤1 := by
  obtain ⟨Ppos,Hpos,_,_,_,_,_⟩ := balanced_counts n hn
  have Np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  let z := occupancyRoot (doubleCount n:ℝ) (singletonCount n:ℝ)
  obtain ⟨zp,zr⟩ := occupancy_spec (by exact_mod_cast Hpos : (0:ℝ)<doubleCount n)
    (by exact_mod_cast Ppos : (0:ℝ)<singletonCount n)
  change 0<z at zp
  have eq := occupancy_root_scale_down (by exact_mod_cast Hpos : (0:ℝ)<doubleCount n)
    (by exact_mod_cast Ppos : (0:ℝ)<singletonCount n) Np
  change 1<1+occupancyRoot _ _ ∧ _ ∧ _
  rw [eq]
  constructor
  · linarith only [div_pos zp Np]
  have zu : z/(n:ℝ)≤1/3 := by
    have nm : n-3+3=n := by omega
    have mr := balanced_root_normalization (n-3)
    have den : 0<((n-3:ℕ):ℝ)+1 := by positivity
    have up := normalizedPrefix_upper (n-3)
    dsimp only at mr
    simp only [nm] at mr
    rw [eq] at mr
    change normalizedPrefix (n-3)=z/(n:ℝ)*((n:ℝ)/(((n-3:ℕ):ℝ)+1)) at mr
    have NN : (((n-3:ℕ):ℝ)+3)=(n:ℝ) := by exact_mod_cast nm
    have row : (z/(n:ℝ))*((n:ℝ)/(((n-3:ℕ):ℝ)+1))=z/(((n-3:ℕ):ℝ)+1) := by field_simp [Np.ne',den.ne']
    have k := up.trans_eq (show (1+2/(((n-3:ℕ):ℝ)+1))/3=(n:ℝ)/(3*(((n-3:ℕ):ℝ)+1)) by
      rw [←NN]
      field_simp [den.ne'] <;> ring)
    rw [mr,row] at k
    have s : z≤(n:ℝ)/3 := by
      rw [show (n:ℝ)/(3*(((n-3:ℕ):ℝ)+1))=((n:ℝ)/3)/(((n-3:ℕ):ℝ)+1) by rw [div_div]] at k
      exact (div_le_div_iff_of_pos_right den).mp k
    exact (div_le_iff₀ Np).mpr (by linarith only [s])
  refine ⟨by linarith only [zu],?_⟩
  change (∑i,(a i:ℝ)/(n:ℝ)/(1+z/(n:ℝ)-1+2*((a i:ℝ)/(n:ℝ))))≤1
  have ee (i : Fin 3) : (a i:ℝ)/(n:ℝ)/(1+z/(n:ℝ)-1+2*((a i:ℝ)/(n:ℝ)))=
      (a i:ℝ)/(z+2*(a i:ℝ)) := by
    rw [show 1+z/(n:ℝ)-1+2*((a i:ℝ)/(n:ℝ))=(z+2*(a i:ℝ))/(n:ℝ) by ring,
      div_div_div_cancel_right₀ Np.ne']
  simp only [ee]
  have r := integer_balanced_occupancy_max n hn a a1 z zp
  have zr' : 2*(doubleCount n:ℝ)/(z+2*(doubleCount n:ℝ))+
      (singletonCount n:ℝ)/(z+2*(singletonCount n:ℝ))=1 := zr
  linarith only [r,zr']

#print axioms integer_balanced_occupancy_max
#print axioms normalized_balanced_occupancy_root
end
end VolumePaper.PairEnd
