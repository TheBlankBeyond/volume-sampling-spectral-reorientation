import VolumePaper.PairEndCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace VolumePaper.PairEnd.Cover

noncomputable def val (i : ℤ) : ℝ := (i:ℝ)/(S:ℝ)
def Holds (I : Interval) (v : ℝ) := val I.lo≤v ∧ v≤val I.hi

private theorem scale_pos : 0<(S:ℝ) := by norm_num [S]
theorem holds_iff (I : Interval) (v : ℝ) : Holds I v ↔ encloses I v := by
  simp only [Holds,encloses,val,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos,mul_comm]

@[simp] theorem val_add (i j : ℤ) : val (i+j)=val i+val j := by simp [val,add_div]
@[simp] theorem val_sub (i j : ℤ) : val (i-j)=val i-val j := by simp [val,sub_div]
@[simp] theorem val_neg (i : ℤ) : val (-i) = -val i := by simp [val,neg_div]
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_one : val S=1 := div_self scale_pos.ne'
@[simp] theorem val_min (i j : ℤ) : val (min i j) = min (val i) (val j) := by
  simp [val,min_div_div_right scale_pos.le]
@[simp] theorem val_max (i j : ℤ) : val (max i j) = max (val i) (val j) := by
  simp [val,max_div_div_right scale_pos.le]

theorem val_down (i j : ℤ) : val (down i j) ≤ val i*val j := by
  have H := Int.ediv_mul_le (i*j) (show S≠0 by decide)
  have h : ((i*j/S:ℤ):ℝ)*(S:ℝ) ≤ (i:ℝ)*(j:ℝ) := by exact_mod_cast H
  change ((i*j/S:ℤ):ℝ)/(S:ℝ) ≤ ((i:ℝ)/(S:ℝ))*((j:ℝ)/(S:ℝ))
  apply (div_le_iff₀ scale_pos).2
  apply (le_div_iff₀ scale_pos).2 at h
  convert h using 1 <;> field_simp [scale_pos.ne']

theorem val_up (i j : ℤ) : val i*val j ≤ val (up i j) := by
  have h := val_down (-i) j
  change val i*val j ≤ val (-(down (-i) j))
  rw [val_neg] at h ⊢
  linarith

def addI (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def subI (a b : Interval) : Interval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def maxI (a b : Interval) : Interval := ⟨max a.lo b.lo,max a.hi b.hi⟩
def minI (a b : Interval) : Interval := ⟨min a.lo b.lo,min a.hi b.hi⟩
def intersectI (a b : Interval) : Interval := ⟨max a.lo b.lo,min a.hi b.hi⟩
def mulI (a b : Interval) : Interval :=
  ⟨min (min (down a.lo b.lo) (down a.lo b.hi)) (min (down a.hi b.lo) (down a.hi b.hi)),
   max (max (up a.lo b.lo) (up a.lo b.hi)) (max (up a.hi b.lo) (up a.hi b.hi))⟩
def mulNatI (q : ℕ) (a : Interval) : Interval := ⟨q*a.lo,q*a.hi⟩
def divNatI (a : Interval) (q : ℕ) : Interval := ⟨a.lo/q,-((-a.hi)/q)⟩
def constI (j : ℤ) : Interval := ⟨j*S,j*S⟩

theorem Holds.add {A B : Interval} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (addI A B) (x+y) := by
  simpa [Holds,addI] using And.intro (add_le_add h.1 g.1) (add_le_add h.2 g.2)
theorem Holds.sub {A B : Interval} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (subI A B) (x-y) := by
  simpa [Holds,subI] using And.intro (sub_le_sub h.1 g.2) (sub_le_sub h.2 g.1)
theorem Holds.max {A B : Interval} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (maxI A B) (max x y) := by
  simpa [Holds,maxI] using And.intro (max_le_max h.1 g.1) (max_le_max h.2 g.2)
theorem Holds.min {A B : Interval} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (minI A B) (min x y) := by
  simpa [Holds,minI] using And.intro (min_le_min h.1 g.1) (min_le_min h.2 g.2)
theorem Holds.inter {A B : Interval} {x : ℝ} (h : Holds A x) (g : Holds B x) :
    Holds (intersectI A B) x := by
  simpa [Holds,intersectI] using And.intro (max_le h.1 g.1) (le_min h.2 g.2)

theorem Holds.mul {A B : Interval} {x y : ℝ} (h : Holds A x) (g : Holds B y) :
    Holds (mulI A B) (x*y) := by
  have lower (i : ℤ) : Min.min (val (down i B.lo)) (val (down i B.hi)) ≤ val i*y := by
    rcases le_total 0 (val i) with hi|hi
    · exact (min_le_left ..).trans ((val_down ..).trans (mul_le_mul_of_nonneg_left g.1 hi))
    · exact (min_le_right ..).trans ((val_down ..).trans (mul_le_mul_of_nonpos_left g.2 hi))
  have upper (i : ℤ) : val i*y ≤ Max.max (val (up i B.lo)) (val (up i B.hi)) := by
    rcases le_total 0 (val i) with hi|hi
    · exact (mul_le_mul_of_nonneg_left g.2 hi).trans ((val_up ..).trans (le_max_right ..))
    · exact (mul_le_mul_of_nonpos_left g.1 hi).trans ((val_up ..).trans (le_max_left ..))
  simp only [Holds,mulI,val_min,val_max]
  rcases le_total 0 y with hy|hy
  · exact ⟨(min_le_left ..).trans ((lower _).trans (mul_le_mul_of_nonneg_right h.1 hy)),
      (mul_le_mul_of_nonneg_right h.2 hy).trans ((upper _).trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans ((lower _).trans (mul_le_mul_of_nonpos_right h.2 hy)),
      (mul_le_mul_of_nonpos_right h.1 hy).trans ((upper _).trans (le_max_left ..))⟩

theorem Holds.mulNat {A : Interval} {x : ℝ} (h : Holds A x) (q : ℕ) :
    Holds (mulNatI q A) ((q:ℝ)*x) := by
  have eq (i : ℤ) : val (q*i) = (q:ℝ)*val i := by simp [val,mul_div_assoc]
  simpa [Holds,mulNatI,eq] using And.intro
    (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg q)) (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg q))

private theorem val_div_le (i : ℤ) {q : ℕ} (hq : 0<q) :
    val (i/q) ≤ val i / (q:ℝ) := by
  have H := Int.ediv_mul_le i (show (q:ℤ)≠0 by exact_mod_cast hq.ne')
  have h : ((i/q:ℤ):ℝ)*(q:ℝ) ≤ (i:ℝ) := by exact_mod_cast H
  have hp : 0<(q:ℝ) := by exact_mod_cast hq
  apply (le_div_iff₀ hp).2
  simpa [val,div_mul_eq_mul_div] using div_le_div_of_nonneg_right h scale_pos.le

theorem Holds.divNat {A : Interval} {x : ℝ} (h : Holds A x) {q : ℕ} (hq : 0<q) :
    Holds (divNatI A q) (x/(q:ℝ)) := by
  have hp : 0<(q:ℝ) := by exact_mod_cast hq
  refine ⟨(val_div_le _ hq).trans (div_le_div_of_nonneg_right h.1 hp.le),
    (div_le_div_of_nonneg_right h.2 hp.le).trans ?_⟩
  have h' := val_div_le (-A.hi) hq
  rw [val_neg,neg_div] at h'
  change _ ≤ val (-((-A.hi)/(q:ℤ)))
  simpa using neg_le_neg h'

theorem holds_const (j : ℤ) : Holds (constI j) (j:ℝ) := by
  have eq : val (j*S)=j := by dsimp [val]; push_cast; field_simp [scale_pos.ne']
  exact ⟨eq.le,eq.ge⟩

end VolumePaper.PairEnd.Cover

