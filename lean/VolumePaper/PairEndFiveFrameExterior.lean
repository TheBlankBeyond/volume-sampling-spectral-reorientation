import VolumePaper.PairEndFiveFrameLocal

namespace VolumePaper.PairEnd.FiveFrameExterior
open Finset FiveFrameLocal
open scoped BigOperators

/-- Dyadic endpoints are stored exactly as integer numerators. The same
generic interval algebra also handles the determinant and its square,
at scales (2^{36}) and (2^{72}), without rounding. -/
structure Range where
  lo : ℤ
  hi : ℤ
  deriving Repr

def scale : ℤ := 262144
def ChartBox := Fin 6→Range

def point (n : ℤ) : Range := ⟨n,n⟩
def sub (a b : Range) : Range := ⟨a.lo-b.hi,a.hi-b.lo⟩
def prod (a b : Range) : Range :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def sqr (a : Range) : Range :=
  ⟨(max 0 (max a.lo (-a.hi)))^2,(max (-a.lo) a.hi)^2⟩

def encloses (a : Range) (x : ℝ) : Prop := (a.lo:ℝ)≤x ∧ x≤(a.hi:ℝ)

theorem encloses_sub {a b : Range} {x y : ℝ} (h : encloses a x) (g : encloses b y) :
    encloses (sub a b) (x-y) := by
  unfold encloses sub
  push_cast
  exact ⟨sub_le_sub h.1 g.2,sub_le_sub h.2 g.1⟩

theorem encloses_prod {a b : Range} {x y : ℝ} (h : encloses a x) (g : encloses b y) :
    encloses (prod a b) (x*y) := by
  have low (i : ℤ) : min ((i:ℝ)*(b.lo:ℝ)) ((i:ℝ)*(b.hi:ℝ))≤(i:ℝ)*y := by
    rcases le_total 0 (i:ℝ) with hi|hi
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left g.1 hi)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left g.2 hi)
  have high (i : ℤ) : (i:ℝ)*y≤max ((i:ℝ)*(b.lo:ℝ)) ((i:ℝ)*(b.hi:ℝ)) := by
    rcases le_total 0 (i:ℝ) with hi|hi
    · exact (mul_le_mul_of_nonneg_left g.2 hi).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left g.1 hi).trans (le_max_left _ _)
  unfold encloses prod
  push_cast
  rcases le_total 0 y with hy|hy
  · exact ⟨(min_le_left _ _).trans ((low _).trans (mul_le_mul_of_nonneg_right h.1 hy)),
      (mul_le_mul_of_nonneg_right h.2 hy).trans ((high _).trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((low _).trans (mul_le_mul_of_nonpos_right h.2 hy)),
      (mul_le_mul_of_nonpos_right h.1 hy).trans ((high _).trans (le_max_left _ _))⟩

theorem encloses_sqr {a : Range} {x : ℝ} (h : encloses a x) : encloses (sqr a) (x^2) := by
  have lo : max 0 (max (a.lo:ℝ) (-a.hi:ℝ))≤|x| :=
    max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
      ((neg_le_neg h.2).trans (neg_le_abs _)))
  have up : |x|≤max (-(a.lo:ℝ)) (a.hi:ℝ) :=
    abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans h.1,h.2.trans (le_max_right _ _)⟩
  unfold encloses sqr
  push_cast
  rw [←sq_abs x]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) lo 2,pow_le_pow_left₀ (abs_nonneg _) up 2⟩

def boxRows (B : ChartBox) : Fin 5→Range×Range :=
  ![(point scale,point 0),(point 0,point scale),(B 0,B 1),(B 2,B 3),(B 4,B 5)]

def weightRange (B : ChartBox) (e : Fin 10) : Range :=
  let i := boxRows B (edges e).1
  let j := boxRows B (edges e).2
  sqr (sub (prod i.1 j.2) (prod i.2 j.1))

def inside (B : ChartBox) (x : Fin 6→ℝ) : Prop :=
  ∀ i,encloses (B i) ((scale:ℝ)*x i)

theorem weight_scaled (B : ChartBox) (x : Fin 6→ℝ) (fits : inside B x) (e : Fin 10) :
    encloses (weightRange B e) ((scale:ℝ)^4*w x e) := by
  have rows (i : Fin 5) :
      encloses (boxRows B i).1 ((scale:ℝ)*(chartRows x i).1) ∧
      encloses (boxRows B i).2 ((scale:ℝ)*(chartRows x i).2) := by
    fin_cases i <;> first
    | exact ⟨fits _,fits _⟩
    | simp [boxRows,chartRows,point,encloses]
  have l := rows (edges e).1
  have r := rows (edges e).2
  have z := encloses_sqr (encloses_sub (encloses_prod l.1 r.2) (encloses_prod l.2 r.1))
  convert z using 1
  unfold w
  ring

def weightCap (B : ChartBox) (e : Fin 10) : ℤ := min (scale^4) (weightRange B e).hi

def strictTest (B : ChartBox) (e : Fin 10) : Bool :=
  decide ((10000000-2*1524030)*(weightRange B e).lo>
    1524030*(∑ f : Fin 10,if adjacent e f then weightCap B f else 0))

theorem strict_sound (B : ChartBox) (x : Fin 6→ℝ) (fits : inside B x)
    (capped : ∀e,w x e≤1) (e : Fin 10) (passed : strictTest B e=true) :
    0<w x e ∧ (1524030/10000000:ℝ)*denominator x e<w x e := by
  let I := (scale:ℝ)^4
  have ip : 0<I := by norm_num [I,scale]
  have W (f : Fin 10) : 0≤w x f := by unfold w; positivity
  have U (f : Fin 10) : I*w x f≤(weightCap B f:ℝ) := by
    simp only [weightCap,Int.cast_min,Int.cast_pow,le_min_iff]
    exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left (capped f) ip.le,
      (weight_scaled B x fits f).2⟩
  have l := (weight_scaled B x fits e).1
  have r := sum_le_sum (s:=univ) (fun f _ =>
    show (if adjacent e f then I*w x f else 0)≤(if adjacent e f then (weightCap B f:ℝ) else 0)
      from by split <;> simp_all only [U,le_refl])
  simp_rw [←mul_ite_zero,←mul_sum] at r
  have t : (10000000-2*1524030:ℝ)*((weightRange B e).lo:ℝ)>
      1524030*(∑ f : Fin 10,if adjacent e f then (weightCap B f:ℝ) else 0) := by
    simp only [strictTest,decide_eq_true_eq] at passed
    exact_mod_cast passed
  have nn : 0≤∑ f : Fin 10,if adjacent e f then w x f else 0 :=
    sum_nonneg (fun f _ => by split <;> first | exact W f | exact le_rfl)
  let s := ∑ f : Fin 10,if adjacent e f then w x f else 0
  have huge : (10000000-2*1524030:ℝ)*(I*w x e)>1524030*(I*s) :=
    ((mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ)≤1524030)).trans_lt t).trans_le
      (mul_le_mul_of_nonneg_left l (by norm_num))
  have sm : (10000000-2*1524030:ℝ)*w x e>1524030*s := by
    apply (mul_lt_mul_iff_right₀ ip).mp
    nlinarith only [huge]
  change 0<w x e ∧ (1524030/10000000:ℝ)*(2*w x e+s)<w x e
  exact ⟨by linarith only [sm,nn],by linarith only [sm]⟩

#print axioms strict_sound

def marker : ℤ := 231635
def markerRadius : ℤ := 1024

def markCoord (j : Fin 3) (swap common axis : Bool) (i : Fin 6) : ℤ :=
  let special := i.val/2=j.val
  let b := if special then 0 else marker
  let sg (v : Bool) : ℤ := if v then -1 else 1
  if swap then
    if i.val%2=0 then b else scale*sg (if special then axis else common)
  else
    if i.val%2=0 then scale else sg common*b

def markTest (B : ChartBox) (j : Fin 3) (swap common axis : Bool) : Bool :=
  decide (∀ i,markCoord j swap common axis i-markerRadius≤(B i).lo ∧
    (B i).hi≤markCoord j swap common axis i+markerRadius)

theorem marker_isolated {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2) :
    |a-(marker:ℝ)/(scale:ℝ)|≤1/100000 := by
  let l := (marker:ℝ)/(scale:ℝ)-1/100000
  let r := (marker:ℝ)/(scale:ℝ)+1/100000
  have lp : 0≤l := by norm_num [l,marker,scale]
  have rp : 0≤r := by norm_num [r,marker,scale]
  have lv : 2*l^4+l^2<2 := by norm_num [l,marker,scale]
  have rv : 2<2*r^4+r^2 := by norm_num [r,marker,scale]
  apply abs_le.mpr
  constructor
  · suffices l≤a by dsimp [l] at this; linarith only [this]
    by_contra! h
    nlinarith only [pow_le_pow_left₀ ap.le h.le 4,pow_le_pow_left₀ ap.le h.le 2,lv,eq]
  · suffices a≤r by dsimp [r] at this; linarith only [this]
    by_contra! h
    nlinarith only [pow_le_pow_left₀ rp h.le 4,pow_le_pow_left₀ rp h.le 2,rv,eq]

theorem tau_below_test {a : ℝ} (eq : 2*a^4+a^2=2) :
    (2-a^2)/8≤(1524030/10000000:ℝ) := by
  let s : ℝ := 2-8*(1524030/10000000)
  have s0 : 0≤s := by norm_num [s]
  have t : 2*s^2+s<2 := by norm_num [s]
  suffices s≤a^2 by dsimp [s] at this; linarith only [this]
  by_contra! h
  nlinarith only [pow_le_pow_left₀ (sq_nonneg a) h.le 2,h,eq,t]

theorem markCoord_repr (j : Fin 3) (swap common axis : Bool) (i : Fin 6) :
    (markCoord j swap common axis i:ℝ)/(scale:ℝ)=
      template ((marker:ℝ)/(scale:ℝ)) j swap common axis i := by
  cases swap <;> cases common <;> cases axis <;>
    by_cases he : i.val%2=0 <;> by_cases hj : i.val/2=j.val <;>
      norm_num [markCoord,template,flipSign,he,hj,scale,marker]

theorem template_lipschitz (a b : ℝ) (j : Fin 3) (swap common axis : Bool) (i : Fin 6) :
    |template a j swap common axis i-template b j swap common axis i|≤|a-b| := by
  cases swap <;> cases common <;> cases axis <;>
    by_cases he : i.val%2=0 <;> by_cases hj : i.val/2=j.val <;>
      simp [template,flipSign,he,hj,abs_nonneg]
  all_goals rw [show -a+b= -(a-b) by ring,abs_neg]

theorem mark_sound (B : ChartBox) (x : Fin 6→ℝ) (h : inside B x)
    (j : Fin 3) (swap common axis : Bool) (check : markTest B j swap common axis=true)
    {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2) :
    ∀ i,|x i-template a j swap common axis i|≤1/200 := by
  intro i
  have t := (of_decide_eq_true check) i
  have l : (markCoord j swap common axis i:ℝ)-(markerRadius:ℝ)≤((B i).lo:ℝ) := by exact_mod_cast t.1
  have u : ((B i).hi:ℝ)≤(markCoord j swap common axis i:ℝ)+(markerRadius:ℝ) := by exact_mod_cast t.2
  have sp : 0<(scale:ℝ) := by norm_num [scale]
  let b := (marker:ℝ)/(scale:ℝ)
  have r : |x i-template b j swap common axis i|≤1/256 := by
    rw [←markCoord_repr]
    apply abs_le.mpr
    have e : (markerRadius:ℝ)/(scale:ℝ)=1/256 := by norm_num [markerRadius,scale]
    have L : ((markCoord j swap common axis i:ℝ)-(markerRadius:ℝ))/(scale:ℝ)≤x i := by
      apply (div_le_iff₀ sp).mpr
      simpa only [mul_comm (x i)] using l.trans (h i).1
    have U : x i≤((markCoord j swap common axis i:ℝ)+(markerRadius:ℝ))/(scale:ℝ) := by
      apply (le_div_iff₀ sp).mpr
      simpa only [mul_comm (x i)] using (h i).2.trans u
    rw [sub_div,e] at L
    rw [add_div,e] at U
    exact ⟨by linarith only [L],by linarith only [U]⟩
  calc
    _ = |(x i-template b j swap common axis i)+
         (template b j swap common axis i-template a j swap common axis i)| := by
           congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1/256+1/100000 := add_le_add r
      ((template_lipschitz b a j swap common axis i).trans
        (by rw [abs_sub_comm]; exact marker_isolated ap eq))
    _ ≤ _ := by norm_num

inductive Tree where
  | order
  | major (e : Fin 10)
  | strict (e : Fin 10)
  | mark (j : Fin 3) (swap common axis : Bool)
  | branch (i : Fin 6) (l r : Tree)

def outer : ChartBox := fun i => ⟨if i=5 then -scale else 0,scale⟩

def mid (B : ChartBox) (i : Fin 6) : ℤ := ((B i).lo+(B i).hi)/2
def lower (B : ChartBox) (i : Fin 6) : ChartBox :=
  fun j => if i=j then ⟨(B j).lo,mid B i⟩ else B j
def upper (B : ChartBox) (i : Fin 6) : ChartBox :=
  fun j => if i=j then ⟨mid B i,(B j).hi⟩ else B j

def checkTree (B : ChartBox) : Tree→Bool
  | .order => decide ((B 0).hi<(B 2).lo)
  | .major e => decide (scale^4<(weightRange B e).lo)
  | .strict e => strictTest B e
  | .mark j swap common axis => markTest B j swap common axis
  | .branch i l r => checkTree (lower B i) l && checkTree (upper B i) r

theorem divide_chart (B : ChartBox) (i : Fin 6) (x : Fin 6→ℝ)
    (fit : inside B x) : inside (lower B i) x ∨ inside (upper B i) x := by
  rcases le_total ((scale:ℝ)*x i) (mid B i:ℝ) with hl|hr
  · left
    intro j
    by_cases e : i=j
    · subst j
      simpa only [lower,if_pos rfl,encloses] using And.intro (fit i).1 hl
    · simpa only [lower,if_neg e] using fit j
  · right
    intro j
    by_cases e : i=j
    · subst j
      simpa only [upper,if_pos rfl,encloses] using And.intro hr (fit i).2
    · simpa only [upper,if_neg e] using fit j

def NearMarker (a : ℝ) (x : Fin 6→ℝ) : Prop :=
  ∃ j : Fin 3, ∃ swap common axis : Bool,
    ∀ i : Fin 6,|x i-template a j swap common axis i|≤1/200

def Adjudicated (a : ℝ) (x : Fin 6→ℝ) : Prop :=
  (∃e,0<w x e ∧ (2-a^2)/8*denominator x e≤w x e) ∨ NearMarker a x

theorem tree_sound (T : Tree) (x : Fin 6→ℝ) (order : x 2≤x 0) (capped : ∀ e,w x e≤1)
    {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2)
    (B : ChartBox) (fit : inside B x) (checked : checkTree B T=true) :
    Adjudicated a x := by
  have sc : 0<(scale:ℝ) := by norm_num [scale]
  induction T generalizing B with
  | order =>
    have h : ((B 0).hi:ℝ)<((B 2).lo:ℝ) := by exact_mod_cast (of_decide_eq_true checked)
    exact False.elim ((not_lt_of_ge (mul_le_mul_of_nonneg_left order sc.le))
      (((fit 0).2.trans_lt h).trans_le (fit 2).1))
  | major e =>
    have h : (scale:ℝ)^4<((weightRange B e).lo:ℝ) := by exact_mod_cast (of_decide_eq_true checked)
    have w0 := (weight_scaled B x fit e).1
    have h' := mul_le_mul_of_nonneg_left (capped e) (pow_nonneg sc.le 4)
    exfalso
    nlinarith only [h,w0,h']
  | strict e =>
    obtain ⟨wp,slack⟩ := strict_sound B x fit capped e checked
    have den : 0≤denominator x e := by
      unfold denominator
      have z := sum_nonneg (s:=univ) (fun f _ => show 0≤(if adjacent e f then w x f else 0)
        from by split <;> first | unfold w; positivity | exact le_rfl)
      linarith only [wp,z]
    exact Or.inl ⟨e,wp,(mul_le_mul_of_nonneg_right (tau_below_test eq) den).trans slack.le⟩
  | mark j swap common axis =>
    exact Or.inr ⟨j,swap,common,axis,mark_sound B x fit j swap common axis checked ap eq⟩
  | branch i l r lIH rIH =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp checked
    exact (divide_chart B i x fit).elim (fun h => lIH (lower B i) h hl) (fun h => rIH (upper B i) h hr)

#print axioms tree_sound

end VolumePaper.PairEnd.FiveFrameExterior
