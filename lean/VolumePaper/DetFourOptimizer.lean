import VolumePaper.DetFourExtremum
import VolumePaper.DetFourQuadratics

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

def sizeSq {n : ℕ} (f : Fin n → ℝ) := ∑ i, f i^2

def maximum (n d : ℕ) : ℝ := sSup {r | ∃ (X : RMat n d) (f : Fin n → ℝ),
  Parseval X ∧ f ∈ unitVectors n ∧ r = quotient d (mass X) f}

theorem maximum_attained {n d : ℕ} (hd : 0<d) (hdn : d≤n) :
    ∃ (X : RMat n d) (f : Fin n → ℝ), Parseval X ∧ f ∈ unitVectors n ∧
      quotient d (mass X) f = maximum n d ∧
      ∀ (Y : RMat n d) (g : Fin n → ℝ), Parseval Y → g ∈ unitVectors n →
        quotient d (mass Y) g ≤ maximum n d := by
  obtain ⟨X,f,hX,hf,hmax⟩ := exists_max_quotient hd hdn
  have hg : IsGreatest {r | ∃ (Y : RMat n d) (g : Fin n → ℝ),
      Parseval Y ∧ g ∈ unitVectors n ∧ r=quotient d (mass Y) g} (quotient d (mass X) f) :=
    ⟨⟨X,f,hX,hf,rfl⟩,by rintro _ ⟨Y,g,hY,hg,rfl⟩; exact hmax Y g hY hg⟩
  have he : maximum n d = quotient d (mass X) f := hg.csSup_eq
  exact ⟨X,f,hX,hf,he.symm,by simpa [he] using hmax⟩

theorem homogeneous_vector {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (c : ℝ) (f : Fin n → ℝ) :
    rayNumerator d p (fun i => c*f i) = c^2 * rayNumerator d p f := by
  unfold rayNumerator
  rw [mul_sum]
  apply sum_congr rfl
  intro H _
  rw [← mul_pow]
  unfold contract
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem raw_homogeneous {n d : ℕ} (hd : 0<d) (hdn : d≤n) (Y : RMat n d) (g : Fin n → ℝ) :
    rayNumerator d (mass Y) g ≤ maximum n d * (d * energy d (mass Y)) * sizeSq g := by
  obtain ⟨_,_,_,_,_,hmax⟩ := maximum_attained hd hdn
  have hnon : 0 ≤ sizeSq g := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hnon.eq_or_lt with hz | hpos
  · have he (i) : g i=0 := by
      have h := single_le_sum (s:=univ) (f:=fun j => g j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      change g i^2 ≤ sizeSq g at h
      nlinarith
    simp [rayNumerator,contract,he,←hz]
  let c := (Real.sqrt (sizeSq g))⁻¹
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have he : c^2 * sizeSq g=1 := by
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  have hu : (fun i => c*g i) ∈ unitVectors n := by
    change ∑ i, (c*g i)^2 = 1
    simpa only [mul_pow,← mul_sum] using he
  have hraw := raw_bound hd (maximum n d) _ (fun V hV => hmax V _ hV hu) Y
  rw [homogeneous_vector] at hraw
  have hh := mul_le_mul_of_nonneg_right hraw hpos.le
  calc
    _ = (c^2 * rayNumerator d (mass Y) g) * sizeSq g := by rw [mul_comm (c^2),mul_assoc,he,mul_one]
    _ ≤ _ := hh

def adjointSlot {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ) (i : Fin n) :=
  ∑ H ∈ layer n (d-1), flatten p i H * contract p f H

private theorem vector_direction {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ)
    (i : Fin n) (a : ℝ) (hunit : sizeSq f=1) (hatt : rayNumerator d p f = a)
    (hub : ∀ g, rayNumerator d p g ≤ a * sizeSq g) :
    adjointSlot d p f i = a*f i := by
  let g (t : ℝ) (j : Fin n) := f j + if j=i then t else 0
  have cg (t H) : contract p (g t) H = contract p f H + t*flatten p i H := by
    simp [g,contract,add_mul,ite_mul,sum_add_distrib]
  have dh : HasDerivAt (fun t => rayNumerator d p (g t)) (2*adjointSlot d p f i) 0 := by
    unfold rayNumerator adjointSlot
    rw [mul_sum]
    apply HasDerivAt.fun_sum
    intro H _
    simp_rw [cg]
    convert (((hasDerivAt_id (0:ℝ)).mul_const (flatten p i H)).const_add (contract p f H)).pow 2 using 1
    simp; ring
  have dhg : HasDerivAt (fun t => sizeSq (g t)) (2*f i) 0 := by
    have he : 2*f i = ∑ j, if j=i then 2*f j else 0 := by simp
    rw [he]
    apply HasDerivAt.fun_sum
    intro j _
    by_cases hj : j=i
    · subst j
      simp only [g,if_true]
      convert ((hasDerivAt_id (0:ℝ)).const_add (f i)).pow 2 using 1 <;> simp
    · simp only [g,hj,if_false,add_zero]
      exact hasDerivAt_const _ _
  have g0 : g 0 = f := by ext j; simp [g]
  have hm : IsLocalMax (fun t => rayNumerator d p (g t) - a*sizeSq (g t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [g0,hatt,hunit,mul_one,sub_self]
    exact sub_nonpos.mpr (hub _)
  have he := hm.hasDerivAt_eq_zero (dh.sub (dhg.const_mul a))
  linarith

/-- At a compact global optimizer the vector and row variations give both
Euler equations, with no auxiliary stationarity assumptions. -/
theorem maximum_equations {n d : ℕ} (hd : 0<d) (hdn : d≤n) :
    ∃ (X : RMat n d) (f : Fin n → ℝ), Parseval X ∧ sizeSq f = 1 ∧
      rayNumerator d (mass X) f = maximum n d * (d * energy d (mass X)) ∧
      (∀ i, adjointSlot d (mass X) f i = (maximum n d * (d * energy d (mass X))) * f i) ∧
      (∀ i, maximum n d * (d * siteEnergy d (mass X) i) =
        siteTail d (mass X) f i +
          (maximum n d * (d * energy d (mass X))) * (f i)^2) := by
  obtain ⟨X,f,hX,hf,hq,hmax⟩ := maximum_attained hd hdn
  have hunit : sizeSq f=1 := hf
  have hpos : 0<(d:ℝ)*energy d (mass X) := mul_pos (by exact_mod_cast hd) (normalizer_pos X hX)
  have hatt := (div_eq_iff hpos.ne').mp hq
  have hEuler (i) := vector_direction d (mass X) f i _ hunit hatt (raw_homogeneous hd hdn X)
  refine ⟨X,f,hX,hunit,hatt,hEuler,fun i => ?_⟩
  have h := physical_stationary_row X f i (maximum n d)
    (fun Y => by simpa [hunit] using raw_homogeneous hd hdn Y f) hatt
  change _ = _ + f i * adjointSlot d (mass X) f i at h
  rw [hEuler] at h
  linarith only [h]

end
end VolumePaper.DetFour

