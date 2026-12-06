import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace VolumeSpectral
open Finset Real
set_option maxHeartbeats 1000000

noncomputable def E {n : ℕ} (p f : Fin n → ℝ) : ℝ := ∑ i, p i*f i
noncomputable def EE {n : ℕ} (p : Fin n → ℝ) (f : Fin n → Fin n → ℝ) : ℝ :=
  E p (fun i => E p (f i))
private theorem line {n : ℕ} (p f g : Fin n → ℝ) (a b : ℝ) :
    E p (fun i => a*f i+b*g i)=a*E p f+b*E p g := by
  unfold E
  simp_rw [show ∀ i, p i*(a*f i+b*g i)=a*(p i*f i)+b*(p i*g i) by intro; ring,
    sum_add_distrib,← mul_sum]
private theorem line2 {n : ℕ} (p : Fin n → ℝ) (f g : Fin n → Fin n → ℝ) (a b : ℝ) :
    EE p (fun i j => a*f i j+b*g i j)=a*EE p f+b*EE p g := by
  unfold EE
  simp_rw [line]
private theorem tensor {n : ℕ} (p f g : Fin n → ℝ) :
    EE p (fun i j => f i*g j)=E p f*E p g := by
  unfold EE E
  simp_rw [show ∀ i j, p j*(f i*g j)=f i*(p j*g j) by intro i j; ring,← mul_sum,← mul_assoc,← sum_mul]
noncomputable def diff {n : ℕ} (th : Fin n → ℝ) (k : ℝ) (i j : Fin n) : ℝ :=
  cos (k*(th i-th j))
private theorem moment {n : ℕ} (p th : Fin n → ℝ) (k : ℝ) :
    EE p (diff th k) = (E p (fun i => cos (k*th i)))^2+
       (E p (fun i => sin (k*th i)))^2 := by
  have h : diff th k=fun i j => 1*(cos (k*th i)*cos (k*th j))+1*(sin (k*th i)*sin (k*th j)) := by
    funext i j; simp [diff,mul_sub,cos_sub]
  rw [h,line2,tensor,tensor]; ring
private theorem marginal {n : ℕ} (p th : Fin n → ℝ)
    (hp : ∑ i, p i=1)
    (hc : E p (fun i => cos (2*th i))=0) (hs : E p (fun i => sin (2*th i))=0) (i : Fin n) :
    E p (fun j => 1-diff th 2 i j)=1 := by
  have expand : (fun j => diff th 2 i j) =
      (fun j => cos (2*th i)*cos (2*th j)+sin (2*th i)*sin (2*th j)) := by
    funext j; simp [diff,mul_sub,cos_sub]
  have z : E p (fun j => diff th 2 i j)=0 := by rw [expand,line,hc,hs]; ring
  simp only [E,mul_sub,mul_one,sum_sub_distrib,hp] at z ⊢
  linarith
noncomputable def Q {n : ℕ} (p : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  EE p (fun i j => T i j*(v i*v j))
private theorem quad {n : ℕ} (p th : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (k : ℝ) :
    EE p (fun i j => T i j*diff th k i j) =
      Q p T (fun i => cos (k*th i))+Q p T (fun i => sin (k*th i)) := by
  have h : (fun i j => T i j*diff th k i j) = fun i j =>
      1*(T i j*(cos (k*th i)*cos (k*th j)))+1*(T i j*(sin (k*th i)*sin (k*th j))) := by
    funext i j; simp [diff,mul_sub,cos_sub,mul_add]
  rw [h,line2]; simp [Q]
private theorem swap {n : ℕ} (p : Fin n → ℝ) (f : Fin n → Fin n → ℝ) :
    EE p (fun i j => f j i)=EE p f := by
  simp only [EE,E,mul_sum,← mul_assoc]
  rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
private theorem diagpart {n : ℕ} (p th v : Fin n → ℝ) (hp : ∑ i, p i=1)
    (hc : E p (fun i => cos (2*th i))=0) (hs : E p (fun i => sin (2*th i))=0) :
    EE p (fun i j => (1-diff th 2 i j)*(v i+v j))=2*E p v := by
  let f := fun i j => (1-diff th 2 i j)*v i
  have hf : EE p f=E p v := by
    have row (i : Fin n) : E p (f i)=v i := by
      have h:=marginal p th hp hc hs i
      unfold E at *; dsimp [f]; simp only [← mul_assoc,← sum_mul,h,one_mul]
    simp [EE,row]
  have sym (i j : Fin n) : diff th 2 j i=diff th 2 i j := by
    unfold diff; rw [show (2:ℝ)*(th j-th i)=-(2*(th i-th j)) by ring,cos_neg]
  have h : (fun i j => (1-diff th 2 i j)*(v i+v j))=fun i j => 1*f i j+1*f j i := by
    funext i j; dsimp [f]; rw [sym i j]; ring
  rw [h,line2,swap p f,hf]; ring

/-- Pair interpolation theorem on the positive-leverage support, using the
weighted Rayleigh inequality for the normalized tail covariance. -/
theorem spectral_pair {n : ℕ} (p th : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (A : ℝ)
    (hp : ∑ i, p i=1) (pos : ∀ i, 0<p i) (hA : 0≤A)
    (hc : E p (fun i => cos (2*th i))=0) (hs : E p (fun i => sin (2*th i))=0)
    (trace : 2*E p (fun i => T i i)≤1)
    (kernel : Q p T (fun i => cos (th i))+Q p T (fun i => sin (th i))=0)
    (ray : ∀ v, Q p T v ≤ (A/2)*E p (fun i => (v i)^2)) :
    ∃ i j, 0 < sin (th i-th j)^2 ∧
      1+(T i i+T j j-2*cos (th i-th j)*T i j)/(sin (th i-th j)^2) ≤ (7+2*A)/3 := by
  let D := fun i j => sin (th i-th j)^2
  let f := fun i j => 1-diff th 2 i j
  let N := fun i j => T i i+T j j-2*cos (th i-th j)*T i j
  have weight (i j) : f i j=2*D i j := by
    dsimp [D,f,diff]; rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq (th i-th j)]
  have Eone : EE p (fun _ _ => (1:ℝ))=1 := by simp [EE,E,hp]
  have d2 := moment p th 2
  rw [hc,hs] at d2
  have d4 := moment p th 4
  have hden : 3/4 ≤ EE p (fun i j => f i j*D i j) := by
    have h : (fun i j => f i j*D i j) = (fun i j =>
      (3/4:ℝ)*1+1*((-1:ℝ)*diff th 2 i j+(1/4:ℝ)*diff th 4 i j)) := by
      funext i j
      dsimp [f,D,diff]
      rw [show (4:ℝ)*(th i-th j)=2*(2*(th i-th j)) by ring]; simp only [cos_two_mul]
      nlinarith [sin_sq_add_cos_sq (th i-th j),
        congrArg (fun x:ℝ => x*(cos (th i-th j)^2)) (sin_sq_add_cos_sq (th i-th j))]
    rw [h,line2,line2,Eone,d2,d4]
    nlinarith [sq_nonneg (E p (fun i => cos (4*th i))),sq_nonneg (E p (fun i => sin (4*th i)))]
  have hnum : EE p (fun i j => f i j*N i j) ≤ 1+A/2 := by
    have trig (x:ℝ) : (1-cos (2*x))*2*cos x=cos x-cos (3*x) := by
      rw [cos_two_mul,cos_three_mul]; ring
    have h : (fun i j => f i j*N i j) = (fun i j =>
      1*((1-diff th 2 i j)*(T i i+T j j))+1*((-1:ℝ)*(T i j*diff th 1 i j)+1*(T i j*diff th 3 i j))) := by
      funext i j
      dsimp [f,N,diff]; simp only [one_mul]; linear_combination -(T i j) * trig (th i-th j)
    rw [h,line2,line2,diagpart p th _ hp hc hs,quad,quad]
    simp only [one_mul,kernel]
    have hh : E p (fun i => cos (3*th i)^2)+E p (fun i => sin (3*th i)^2)=1 := by
      simp only [E,← sum_add_distrib,← mul_add,cos_sq_add_sin_sq,mul_one,hp]
    nlinarith only [trace,ray (fun i => cos (3*th i)),ray (fun i => sin (3*th i)),
      congrArg (fun z:ℝ => (A/2)*z) hh]
  let B := (4+2*A)/3
  have hav : EE p (fun i j => 1*(f i j*N i j)+(-B)*(f i j*D i j)) ≤ 0 := by
    rw [line2]
    have hb : 0≤B := by dsimp [B]; positivity
    have := mul_le_mul_of_nonneg_left hden hb
    dsimp [B] at *; nlinarith only [this,hnum]
  by_contra! hn
  have wp (i j) : 0≤f i j := by rw [weight]; dsimp [D]; positivity
  let val := fun i j => p i*(p j*(1*(f i j*N i j)+(-B)*(f i j*D i j)))
  have good (i j) (hy : 0<D i j) : 0<val i j := by
    have hh:=hn i j hy
    have bad : B < N i j / D i j := by dsimp [B,N,D]; linarith
    have bd := (lt_div_iff₀ hy).mp bad
    have hw: 0<f i j := by rw [weight]; positivity
    dsimp [val]; apply mul_pos (pos i); apply mul_pos (pos j)
    nlinarith only [mul_pos hw (sub_pos.mpr bd)]
  have non (i j) : 0≤val i j := by
    by_cases h:0<D i j
    · exact (good i j h).le
    · have h0 : D i j=0 := by dsimp [D] at *; exact le_antisymm (le_of_not_gt h) (sq_nonneg _)
      simp [val,weight,h0]
  have ex : ∃ i j, 0<D i j := by
    by_contra! h
    have zero (i j) : D i j=0 := le_antisymm (h i j) (sq_nonneg _)
    simp [EE,E,zero] at hden
    norm_num at hden
  obtain ⟨i,j,hi⟩:=ex
  have hj:=single_le_sum (f:=fun l => val i l) (fun l _ => non i l) (mem_univ j)
  have hz:=single_le_sum (f:=fun l => ∑ l',val l l') (fun l _ => sum_nonneg (fun l' _ => non l l')) (mem_univ i)
  have vv : EE p (fun i j => 1*(f i j*N i j)+(-B)*(f i j*D i j))=∑ i,∑ j,val i j := by
    simp [EE,E,val,mul_sum]
  rw [vv] at hav
  linarith [good i j hi]
#print axioms spectral_pair
end VolumeSpectral


