import VolumePaper.FixedEndDirectTrial
import VolumePaper.UniversalESP

namespace VolumePaper.FixedEnd
open Finset VolumeGeneral VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

/-- Signed coefficient of exp(s z), with negative degrees set to zero. -/
def poissonCoefficient (s : ℝ) (j : ℤ) : ℝ :=
  if j<0 then 0 else s^j.toNat/(j.toNat.factorial:ℝ)

/-- Multiply the supplied coefficient sequence by all finite linear head
factors, retaining exact zero conventions for negative degrees. -/
def headProduct : List ℝ → (ℤ → ℝ) → ℤ → ℝ
  | [], Z, j => Z j
  | u::H, Z, j => headProduct H Z j+u*headProduct H Z (j-1)

private theorem esp_negative (l : List ℝ) (i : ℤ) (hi : i<0) : esp l i=0 := by
  induction l generalizing i with
  | nil => simp [esp,ne_of_lt hi]
  | cons x l ih => simp [esp,ih i hi,ih (i-1) (by omega)]

private theorem headProduct_esp (H T : List ℝ) (j : ℤ) :
    headProduct H (esp T) j=esp (H++T) j := by
  induction H generalizing j with
  | nil => rfl
  | cons u H ih => simp [headProduct,esp,ih]

/-- The ordered coefficient comparison is preserved by each fixed
nonnegative head factor. This avoids having to pass through an infinite
sequence of physical tail-splitting operations. -/
theorem headProduct_order (H : List ℝ) (hp : ∀ x∈H,0≤x) (A B : ℤ → ℝ)
    (h : ∀ i j,i≤j → A j*B i≤A i*B j) :
    ∀ i j,i≤j → headProduct H A j*headProduct H B i≤headProduct H A i*headProduct H B j := by
  induction H with
  | nil => exact h
  | cons u H ih =>
    have up := hp u (by simp)
    have ord := ih (fun x hx => hp x (by simp [hx]))
    intro i j hij
    rcases eq_or_lt_of_le hij with eq | lt
    · rw [eq]
    · dsimp only [headProduct]
      nlinarith only [ord i j hij,
        mul_le_mul_of_nonneg_left (ord (i-1) j (by omega)) up,
        mul_le_mul_of_nonneg_left (ord i (j-1) (by omega)) up,
        mul_le_mul_of_nonneg_left (ord (i-1) (j-1) (by omega)) (sq_nonneg u)]

/-- Giving the mass of a finite positive tail to exponential dust increases
every adjacent coefficient quotient, after retaining *any* nonnegative
head list. The statement is cross-multiplied and includes all degrees. -/
theorem dust_dominates_physical_mean {n : ℕ} (T : Fin n → ℝ) (ht : ∀ i,0≤T i)
    (s : ℝ) (hs : 0<s) (mass : ∑ i,T i=s) (H : List ℝ) (hh : ∀ x∈H,0≤x) (k : ℕ) :
    esp (H++List.ofFn T) (k+1) * headProduct H (poissonCoefficient s) k ≤
      esp (H++List.ofFn T) k * headProduct H (poissonCoefficient s) (k+1) := by
  let E (j : ℕ) := elementary T j
  let P (j : ℕ) := s^j/(j.factorial:ℝ)
  have pp j : 0<P j := div_pos (pow_pos hs _) (by positivity)
  have count (j : ℕ) : ((j:ℝ)+1)*E (j+1)≤s*E j := by
    simpa [E,elementary,espOn,mass] using esp_count T ht univ j
  have ratio (j : ℕ) : E (j+1)/P (j+1)≤E j/P j := by
    apply (div_le_div_iff₀ (pp _) (pp _)).mpr
    have fac : (0:ℝ)<j.factorial := by positivity
    have fac1 : (0:ℝ)<j+1 := by positivity
    dsimp [P]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
    nlinarith only [count j]
  have all : Antitone (fun j => E j/P j) := antitone_nat_of_succ_le ratio
  have base (i j : ℤ) (ord : i≤j) :
      esp (List.ofFn T) j*poissonCoefficient s i≤esp (List.ofFn T) i*poissonCoefficient s j := by
    by_cases neg : i<0
    · simp [poissonCoefficient,neg,esp_negative _ i neg]
    obtain ⟨a,rfl⟩ : ∃ a : ℕ,i=(a:ℤ) := ⟨i.toNat,(Int.toNat_of_nonneg (le_of_not_gt neg)).symm⟩
    obtain ⟨b,rfl⟩ : ∃ b : ℕ,j=(b:ℤ) := ⟨j.toNat,(Int.toNat_of_nonneg (by omega)).symm⟩
    simp only [universal_esp_ofFn,poissonCoefficient,Int.natCast_nonneg,not_false_eq_true,
      not_lt.mpr (Int.natCast_nonneg a),not_lt.mpr (Int.natCast_nonneg b),if_false,Int.toNat_natCast]
    exact (div_le_div_iff₀ (pp b) (pp a)).mp (all (by exact_mod_cast ord))
  simpa only [headProduct_esp] using headProduct_order H hh _ _ base (k:ℤ) (k+1) (by omega)

end
end VolumePaper.FixedEnd
