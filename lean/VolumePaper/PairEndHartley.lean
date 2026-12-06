import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import VolumePaper.FrameModel

namespace VolumePaper.PairEnd.Hartley
open Complex Finset Matrix VolumePaper.Model
open scoped BigOperators ComplexConjugate

private noncomputable def step (n : ℕ) (m : ℤ) : ℂ :=
  exp (((m:ℂ)/(n:ℂ))*(2*(Real.pi:ℂ)*I))

private noncomputable def wave (n : ℕ) (m : ℤ) (i : Fin n) : ℂ := (step n m)^i.val

noncomputable def cas (n : ℕ) (m : ℤ) (i : Fin n) : ℝ := (wave n m i).re+(wave n m i).im

@[simp] theorem cas_zero (n : ℕ) (i : Fin n) : cas n 0 i=1 := by simp [cas,wave,step]

private theorem step_period {n : ℕ} (hn : 0<n) (m : ℤ) : (step n m)^n=1 := by
  rw [step,←Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  refine ⟨m,?_⟩
  have hnz : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hnz]

private theorem step_one {n : ℕ} (hn : 0<n) {m : ℤ} (h : step n m=1) : (n:ℤ)∣m := by
  obtain ⟨v,hv⟩ := Complex.exp_eq_one_iff.mp h
  have nz : (2*(Real.pi:ℂ)*I)≠0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have H : (m:ℂ)/(n:ℂ)=v := mul_right_cancel₀ nz hv
  obtain ⟨hnz⟩ : Nonempty ((n:ℂ)≠0) := ⟨by exact_mod_cast hn.ne'⟩
  have hh := (div_eq_iff hnz).mp H
  exact ⟨v,by exact_mod_cast (hh.trans (mul_comm _ _))⟩

private theorem wave_sum {n : ℕ} (hn : 0<n) (m : ℤ) :
    (∑i : Fin n,wave n m i)=if step n m=1 then (n:ℂ) else 0 := by
  by_cases h : step n m=1
  · simp [wave,h]
  · rw [if_neg h]
    have hh := geom_sum_mul (step n m) n
    rw [step_period hn,sub_self] at hh
    have H := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr h)
    simpa only [wave,Fin.sum_univ_eq_sum_range] using H

private theorem step_add (n : ℕ) (m l : ℤ) : step n (m+l)=step n m*step n l := by
  dsimp [step]
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem step_conj (n : ℕ) (m : ℤ) : conj (step n m)=step n (-m) := by
  dsimp [step]
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,map_div₀,Complex.conj_ofReal,map_natCast,map_intCast,Complex.conj_I,Int.cast_neg,map_ofNat]
  ring

private theorem wave_add (n : ℕ) (m l : ℤ) (i : Fin n) :
    wave n (m+l) i=wave n m i*wave n l i := by simp [wave,step_add,mul_pow]

private theorem wave_neg (n : ℕ) (m : ℤ) (i : Fin n) :
    wave n (-m) i=conj (wave n m i) := by simp [wave,←step_conj]

private theorem wave_norm (n : ℕ) (m : ℤ) (i : Fin n) :
    (wave n m i).re^2+(wave n m i).im^2=1 := by
  have H : wave n m i*conj (wave n m i)=1 := by
    rw [←wave_neg,←wave_add,add_neg_cancel]
    simp [wave,step]
  have h := congrArg Complex.re H
  simpa [Complex.mul_re,pow_two] using h

theorem cas_pair (n : ℕ) (m : ℤ) (i : Fin n) : (cas n m i)^2+(cas n (-m) i)^2=2 := by
  dsimp only [cas]
  rw [wave_neg]
  simp only [Complex.conj_re,Complex.conj_im]
  nlinarith only [wave_norm n m i]

theorem cas_pair_error (n : ℕ) (m : ℤ) (i : Fin n) : |(cas n m i)^2-1|≤1 := by
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (cas n m i)],
    by nlinarith only [cas_pair n m i,sq_nonneg (cas n (-m) i)]⟩

theorem cas_orthogonal {n : ℕ} (hn : 0<n) (m l : ℤ) (res : (n:ℤ)∣m-l → m=l) :
    ∑i : Fin n,cas n m i*cas n l i=if m=l then (n:ℝ) else 0 := by
  have prod (i : Fin n) : cas n m i*cas n l i=(wave n (m-l) i).re+(wave n (m+l) i).im := by
    rw [sub_eq_add_neg,wave_add,wave_add,wave_neg]
    simp only [cas,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  simp only [prod,sum_add_distrib,←Complex.re_sum,←Complex.im_sum,wave_sum hn]
  have imzero : (if step n (m+l)=1 then (n:ℂ) else 0).im=0 := by split <;> simp
  rw [imzero,add_zero]
  by_cases eq : m=l
  · subst l
    simp [step]
  · have hs : step n (m-l)≠1 := fun h => eq (res (step_one hn h))
    simp [eq,hs]

/-- Every dimension admits a real orthogonal Hartley basis. Opposite
frequencies have constant combined squared entries, enabling arbitrarily
close-to-flat weighted bulk diagonals by assigning neighboring weights. -/
theorem hartley_parseval {n : ℕ} (hn : 0<n) (f : Fin n → ℤ)
    (sep : ∀i j,(n:ℤ)∣f i-f j → i=j) :
    Parseval (fun i j : Fin n => cas n (f j) i/Real.sqrt n) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,div_mul_div_comm,
    Real.mul_self_sqrt (show 0≤(n:ℝ) by positivity),←sum_div]
  have H := cas_orthogonal hn (f i) (f j) (fun hd => congrArg f (sep i j hd))
  rw [H]
  by_cases h : i=j
  · subst j; simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne']
  · have hf : f i≠f j := fun eq => h (sep i j (by rw [eq,sub_self]; exact dvd_zero _))
    simp [h,hf]

end VolumePaper.PairEnd.Hartley

