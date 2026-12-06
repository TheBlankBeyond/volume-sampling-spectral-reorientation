import VolumePaper.DetFourMean
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

abbrev Labels (n : ℕ) := Finset (Fin n)

def layer (n d : ℕ) : Finset (Labels n) := univ.filter (fun J => J.card = d)

@[simp] theorem mem_layer {n d : ℕ} {J : Labels n} : J ∈ layer n d ↔ J.card = d := by
  simp [layer]

/-- Unnormalized one-slot flattening on unordered tails. The (d-1)! identical
tail orderings have been combined. -/
def flatten {n : ℕ} (p : Labels n → ℝ) (i : Fin n) (H : Labels n) : ℝ :=
  if i ∈ H then 0 else p (insert i H)

def contract {n : ℕ} (p : Labels n → ℝ) (f : Fin n → ℝ) (H : Labels n) : ℝ :=
  ∑ i, f i * flatten p i H

def energy {n : ℕ} (d : ℕ) (p : Labels n → ℝ) : ℝ :=
  ∑ J ∈ layer n d, p J ^ 2

def rayNumerator {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ H ∈ layer n (d-1), contract p f H ^ 2

def density {n : ℕ} (d : ℕ) (p : Labels n → ℝ) : Square n :=
  fun i j => (∑ H ∈ layer n (d-1), flatten p i H * flatten p j H) / (d * energy d p)

private theorem super_layer {n d : ℕ} (H : Labels n) (hd : H.card+1=d) :
    (layer n d).filter (H ⊆ ·) = Hᶜ.image (fun i => insert i H) := by
  ext J
  simp only [mem_filter,mem_layer,mem_image,mem_compl]
  constructor
  · rintro ⟨hJ,hsub⟩
    have hcard : (J \ H).card = 1 := by rw [card_sdiff_of_subset hsub]; omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hcard
    have hmem : i ∈ J \ H := by simp [hi]
    refine ⟨i, (mem_sdiff.mp hmem).2, ?_⟩
    rw [← singleton_union, ← hi,sdiff_union_of_subset hsub]
  · rintro ⟨i,hi,rfl⟩
    exact ⟨by rw [card_insert_of_notMem hi,hd],subset_insert _ _⟩

theorem sum_flatten {n d : ℕ} (p : Labels n → ℝ) (H : Labels n) (hd : H.card+1=d) :
    (∑ i, flatten p i H) = ∑ J ∈ layer n d, if H ⊆ J then p J else 0 := by
  rw [← sum_filter,super_layer H hd,sum_image H.insert_inj_on']
  simp [flatten,sum_ite]
  congr 1
  ext
  simp

theorem contract_one {n d : ℕ} (U : RMat n d) (hU : Parseval U) (H : Labels n)
    (hd : H.card+1=d) : contract (mass U) (fun _ => 1) H = mass U H := by
  simp only [contract,one_mul,sum_flatten _ _ hd]
  exact extension_mass U hU H hd

theorem rayleigh_numerator {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ) :
    ∑ i, f i * ∑ j, density d p i j * f j =
      rayNumerator d p f / (d * energy d p) := by
  simp only [density,div_mul_eq_mul_div,←sum_div,←mul_div_assoc]
  congr 1
  unfold rayNumerator
  simp_rw [sum_mul]
  conv_lhs =>
    enter [2, i, 2]
    rw [sum_comm]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  unfold contract
  rw [pow_two,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Rayleigh identity at the all-ones vector, using its unnormalized squared
length n. Dividing this identity by n gives the manuscript unit-vector law. -/
theorem samplingMean_eq_density {n d : ℕ} (U : RMat n d) (hU : Parseval U) (hd : 0 < d) :
    samplingMean U = d * (∑ i, ∑ j, density d (mass U) i j) := by
  have hq := rayleigh_numerator d (mass U) (fun _ => 1)
  simp only [one_mul,mul_one] at hq
  rw [hq,samplingMean_eq U hU hd]
  have he : energy d (mass U) = normalizer U := rfl
  rw [he]
  have hN := normalizer_pos U hU
  have hr : (0:ℝ)<d := by exact_mod_cast hd
  have hnum : rayNumerator d (mass U) (fun _ => 1) =
      ∑ H ∈ layer n (d-1), mass U H^2 := by
    apply sum_congr rfl
    intro H hH
    rw [contract_one U hU H (by have := mem_layer.mp hH; omega)]
  rw [hnum]
  change _ / normalizer U = (d:ℝ) * (_ / ((d:ℝ) * normalizer U))
  field_simp
  rfl

/-- One-row change of the squared determinant amplitudes by the factor 1+t. -/
def scale {n : ℕ} (i : Fin n) (t : ℝ) (p : Labels n → ℝ) (J : Labels n) : ℝ :=
  if i ∈ J then (1+t)*p J else p J

def siteEnergy {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (i : Fin n) : ℝ :=
  ∑ J ∈ layer n d, if i ∈ J then p J^2 else 0

def siteTail {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ H ∈ layer n (d-1), if i ∈ H then contract p f H ^ 2 else 0

private theorem contract_scale {n : ℕ} (i : Fin n) (p : Labels n → ℝ) (f : Fin n → ℝ)
    (H : Labels n) (t : ℝ) :
    contract (scale i t p) f H = contract p f H +
      t*(if i ∈ H then contract p f H else f i * flatten p i H) := by
  by_cases hi : i ∈ H
  · rw [if_pos hi]
    unfold contract
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ H <;> simp [flatten,scale,hj,hi] <;> ring
  · rw [if_neg hi]
    have hsum : ∑ j, (if j = i then t*(f i * flatten p i H) else 0) =
        t*(f i * flatten p i H) := by simp
    rw [← hsum,contract,contract,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases he : j = i
    · subst j; simp [flatten,scale,hi]; ring
    · by_cases hj : j ∈ H <;> simp [flatten,scale,hi,hj,he,Ne.symm he]

private theorem scaled_energy_deriv {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => energy d (scale i t p)) (2 * siteEnergy d p i) 0 := by
  unfold energy siteEnergy
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro J _
  by_cases hi : i ∈ J
  · simp only [scale,hi,if_true]
    convert ((((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (p J)).pow 2) using 1 <;> simp <;> ring
  · simp only [scale,hi,if_false,mul_zero]
    exact hasDerivAt_const _ _

private theorem scaled_numerator_deriv {n : ℕ} (d : ℕ) (p : Labels n → ℝ)
    (f : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => rayNumerator d (scale i t p) f)
      (2 * (siteTail d p f i + f i * ∑ H ∈ layer n (d-1), flatten p i H * contract p f H)) 0 := by
  unfold rayNumerator siteTail
  rw [Finset.mul_sum _ _ (f i),← sum_add_distrib,mul_sum]
  apply HasDerivAt.fun_sum
  intro H _
  simp_rw [contract_scale]
  have hd := (((hasDerivAt_id (0:ℝ)).mul_const
    (if i ∈ H then contract p f H else f i * flatten p i H)).const_add (contract p f H)).pow 2
  convert hd using 1
  by_cases hi : i ∈ H <;> simp [hi,flatten] <;> ring

/-- At a local extremum of the rescaled Rayleigh quotient, the first derivative
splits into the distinguished slot and the remaining tail slots. -/
theorem stationary_row {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ)
    (i : Fin n) (a : ℝ)
    (hmax : IsLocalMax (fun t : ℝ =>
      rayNumerator d (scale i t p) f - a * (d * energy d (scale i t p))) 0) :
    a * (d * siteEnergy d p i) =
      siteTail d p f i + f i * ∑ H ∈ layer n (d-1), flatten p i H * contract p f H := by
  have he := ((scaled_energy_deriv d p i).const_mul (d:ℝ)).const_mul a
  have hn := scaled_numerator_deriv d p f i
  have hzero := hmax.hasDerivAt_eq_zero (hn.sub he)
  linarith

end
end VolumePaper.DetFour

