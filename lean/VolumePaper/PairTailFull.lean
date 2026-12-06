import VolumePaper.SpectralPair
import VolumePaper.FrameModel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace VolumePaper.PairTail

open Finset Real VolumeSpectral Matrix VolumePaper.Model
open scoped BigOperators
set_option maxHeartbeats 1600000

private theorem sum_div {ι : Type*} {s : Finset ι} (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Zero-mass physical rows may be discarded in the planar averaging law.
The two labels returned by the law have positive mass. -/
theorem supported_pair {n : ℕ} (p th : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (A : ℝ)
    (hp : ∑ i, p i=1) (pos : ∀ i, 0≤p i) (hA : 0≤A)
    (hc : E p (fun i => cos (2*th i))=0) (hs : E p (fun i => sin (2*th i))=0)
    (trace : 2*E p (fun i => T i i)≤1)
    (kernel : Q p T (fun i => cos (th i))+Q p T (fun i => sin (th i))=0)
    (ray : ∀ v, Q p T v ≤ (A/2)*E p (fun i => (v i)^2)) :
    ∃ i j, 0 < p i ∧ 0 < p j ∧ 0 < sin (th i-th j)^2 ∧
      1+(T i i+T j j-2*cos (th i-th j)*T i j)/(sin (th i-th j)^2) ≤ (7+2*A)/3 := by
  classical
  let s : Finset (Fin n) := univ.filter (fun i => 0 < p i)
  let e := (Fintype.equivFin ↥s).symm
  let l := fun i => (e i).val
  have hpos i : 0 < p (l i) := (mem_filter.mp (e i).property).2
  have reduce (f : Fin n → ℝ) : E (fun i => p (l i)) (fun i => f (l i)) = E p f := by
    unfold E
    calc
      _ = ∑ i : s, p i * f i := e.sum_comp (fun i : s => p i * f i)
      _ = ∑ i ∈ s, p i * f i := sum_attach s (fun i => p i * f i)
      _ = _ := sum_subset (subset_univ _) (by
        intro i _ hi
        have h : p i = 0 := le_antisymm (le_of_not_gt (by simpa [s] using hi)) (pos i)
        simp [h])
  have qreduce (v : Fin n → ℝ) :
      Q (fun i => p (l i)) (fun i j => T (l i) (l j)) (fun i => v (l i)) = Q p T v := by
    unfold Q EE
    have row (i) := reduce (fun j => T (l i) j * (v (l i)*v j))
    simp_rw [row]
    exact reduce (fun i => E p (fun j => T i j * (v i*v j)))
  have hpp := reduce (fun _ => 1)
  simp only [E,mul_one,hp] at hpp
  have kr := kernel
  rw [← qreduce, ← qreduce] at kr
  obtain ⟨i,j,hd,hh⟩ := spectral_pair (fun i => p (l i)) (fun i => th (l i))
    (fun i j => T (l i) (l j)) A hpp hpos hA
    ((reduce _).trans hc) ((reduce _).trans hs)
    (by rw [reduce (fun i => T i i)]; exact trace) kr (by
      intro v
      let ext := fun i : Fin n => if hi : i ∈ s then v (e.symm ⟨i, hi⟩) else 0
      have hext i : ext (l i) = v i := by simp [ext, l, (e i).property]
      have rq := qreduce ext
      simp only [hext] at rq
      have re := reduce (fun i => ext i ^ 2)
      simp only [hext] at re
      rw [rq,re]
      exact ray _)
  exact ⟨l i,l j,hpos i,hpos j,hd,hh⟩

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i*v i

def form {n : ℕ} (T : Square n) (v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i*(T i j*w j)

/-- Matrix form of the pair-interpolation bound, in the original physical
labels and without normalization of the covariance trace. The denominator
is the squared determinant of the actual two-row restriction. -/
theorem covariance_pair {n : ℕ} (u v : Fin n → ℝ) (T : Square n) (A : ℝ)
    (hu : dot u u=1) (hv : dot v v=1) (huv : dot u v=0)
    (hA : 0 ≤ A) (hS : 0 < T.trace) (diag : ∀ i, 0 ≤ T i i)
    (kernel : form T u u + form T v v = 0)
    (ray : ∀ w, form T w w ≤ A * dot w w) :
    ∃ i j, i ≠ j ∧ u i*v j-v i*u j ≠ 0 ∧
      T.trace + ((u j^2+v j^2)*T i i+(u i^2+v i^2)*T j j
        -2*(u i*u j+v i*v j)*T i j)/(u i*v j-v i*u j)^2 ≤
        (7*T.trace+2*A)/3 := by
  classical
  let z := fun i => Complex.mk (u i) (v i)
  let r := fun i => ‖z i‖
  let th := fun i => Complex.arg (z i)
  let p := fun i => r i ^ 2 / 2
  let S := T.trace
  let W := fun i j => T i j / (r i * r j * S)
  have rcos (i) : r i * cos (th i) = u i := Complex.norm_mul_cos_arg _
  have rsin (i) : r i * sin (th i) = v i := Complex.norm_mul_sin_arg _
  have rsq (i) : r i^2 = u i^2 + v i^2 := by
    calc
      _ = (r i*cos (th i))^2 + (r i*sin (th i))^2 := by
        rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
      _ = _ := by rw [rcos,rsin]
  have pp i : 0 ≤ p i := by dsimp [p]; positivity
  have ps : ∑ i, p i = 1 := by
    simp only [p,rsq,sum_div,sum_add_distrib,sq]
    change (dot u u + dot v v)/2=1
    rw [hu,hv]; norm_num
  have mcos : E p (fun i => cos (2*th i)) = 0 := by
    have iden (i) : p i*cos (2*th i)=(u i*u i-v i*v i)/2 := by
      dsimp [p]; rw [cos_two_mul,← rcos i,← rsin i]
      nlinarith only [congrArg (fun x : ℝ => (r i)^2*x) (cos_sq_add_sin_sq (th i))]
    simp only [E,iden,sum_div,sum_sub_distrib]
    change (dot u u - dot v v)/2=0
    rw [hu,hv]; norm_num
  have msin : E p (fun i => sin (2*th i)) = 0 := by
    have iden (i) : p i*sin (2*th i)=u i*v i := by
      dsimp [p]; rw [sin_two_mul,← rcos i,← rsin i]; ring
    simpa only [E,iden,dot] using huv
  have hS0 : S ≠ 0 := ne_of_gt hS
  have tr : 2*E p (fun i => W i i) ≤ 1 := by
    have hs i : 2*(p i*W i i) ≤ T i i / S := by
      by_cases h : r i = 0
      · simp only [p,h,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,mul_zero]
        exact div_nonneg (diag i) hS.le
      · dsimp [p,W]; apply le_of_eq; field_simp <;> ring
    have := sum_le_sum (fun i (_ : i ∈ univ) => hs i)
    simpa only [E,← mul_sum,sum_div, show ∑ i, T i i = S from rfl,div_self hS0] using this
  have qr (w : Fin n → ℝ) :
      Q p W w = form T (fun i => r i*w i) (fun j => r j*w j) / (4*S) := by
    have iden i j : p i*(p j*(W i j*(w i*w j))) =
        ((r i*w i)*(T i j*(r j*w j)))/(4*S) := by
      by_cases hi : r i = 0
      · simp [p,W,hi]
      by_cases hj : r j = 0
      · simp [p,W,hj]
      dsimp [p,W]; field_simp; ring
    simp only [Q,EE,E,form,mul_sum,iden,sum_div]
  have kr : Q p W (fun i => cos (th i)) + Q p W (fun i => sin (th i)) = 0 := by
    simp only [qr,rcos,rsin,← add_div,kernel,zero_div]
  have rr (w : Fin n → ℝ) : Q p W w ≤ (A/S/2)*E p (fun i => (w i)^2) := by
    have norm : E p (fun i => (w i)^2) = dot (fun i => r i*w i) (fun i => r i*w i)/2 := by
      simp only [E,p,dot,← sum_div]
      apply sum_congr rfl; intro i _; ring
    rw [qr,norm]
    calc
      _ ≤ (A * dot (fun i => r i*w i) (fun i => r i*w i))/(4*S) :=
        div_le_div_of_nonneg_right (ray _) (by positivity)
      _ = _ := by ring
  obtain ⟨i,j,hpi,hpj,hd,hb⟩ := supported_pair p th W (A/S) ps pp
      (div_nonneg hA hS.le) mcos msin tr kr rr
  have hij : i ≠ j := by intro eq; subst j; simp at hd
  have ri : r i ≠ 0 := by intro h; simp [p,h] at hpi
  have rj : r j ≠ 0 := by intro h; simp [p,h] at hpj
  have sd : sin (th i-th j) ≠ 0 := by intro h; simp [h] at hd
  have hdet : u i*v j-v i*u j = -(r i*r j*sin (th i-th j)) := by
    rw [← rcos i,← rcos j,← rsin i,← rsin j,sin_sub]; ring
  have hdot : u i*u j+v i*v j = r i*r j*cos (th i-th j) := by
    rw [← rcos i,← rcos j,← rsin i,← rsin j,cos_sub]; ring
  refine ⟨i,j,hij,by rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ri rj) sd),?_⟩
  rw [← rsq i,← rsq j,hdet,hdot]
  change S + _ ≤ (7*S+2*A)/3
  calc
    _ = S*(1+(W i i+W j j-2*cos (th i-th j)*W i j)/sin (th i-th j)^2) := by
      dsimp [W]; field_simp <;> ring
    _ ≤ S*((7+2*(A/S))/3) := mul_le_mul_of_nonneg_left hb hS.le
    _ = _ := by field_simp <;> ring

end VolumePaper.PairTail
