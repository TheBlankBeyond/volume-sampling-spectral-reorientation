import VolumePaper.FixedEndInverseDyadicSize
import VolumePaper.FixedEndBands

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
noncomputable section

def inverseDust (M : ℕ) : ℝ := ((M:ℝ)^2)⁻¹

def inverseNoise (l M : ℕ) : ℝ := inverseDust M^2 / ((M:ℝ)*(l:ℝ)^2)

def inverseDepth (l M r : ℕ) : ℕ :=
  M+((r+1).choose 2+1)+1+⌈((r+1).choose 2+1:ℕ)* (r:ℝ) / (inverseDust M * (M:ℝ)⁻¹)⌉₊

def inverseTailCap (l M r : ℕ) : ℝ :=
  min (inverseDust M/((l:ℝ)^2))
    (inverseNoise l M /(32*(inverseDepth l M r:ℝ)*(⌈(30/(inverseNoise l M/8))^4⌉₊+1:ℕ)))

def inverseBandRank (l M : ℕ) : ℕ → ℕ
  | 0 => l
  | j+1 => let r := inverseBandRank l M j; r+1+⌈(inverseTailCap l M r)⁻¹⌉₊

def inverseBandCount (M : ℕ) := 4*M^3

theorem inverse_cut_constants {l M : ℕ} (hl : 0<l) (hm : 4*(l+1)≤M) (r : ℕ) :
    let δ := inverseDust M
    let η := inverseNoise l M
    let H := inverseDepth l M r
    let A := inverseTailCap l M r
    let f := η/8
    let C := (⌈(30/f)^4⌉₊:ℝ)
    0<δ ∧ 0<η ∧ η≤1 ∧ 0<f ∧ f<1 ∧ M≤H ∧ (r+1).choose 2+1<H ∧
    0<A ∧ A≤δ/(l:ℝ)^2 ∧ 2*(H:ℝ)*A≤η/8 ∧
    2*(H:ℝ)*C*A≤η/8 ∧
    (∀ h : ℕ,H≤h → ∀ s : ℝ,δ≤s →
      (((r+1).choose 2+1:ℕ):ℝ)*(r:ℝ)/(h*s)≤(M:ℝ)⁻¹ ∧
      (l:ℝ)^2*η/s^2≤(M:ℝ)⁻¹) ∧
    (∀ S : ℝ,0≤S → S≤1 →
      (l:ℝ)*δ/(1/2)+ (l:ℝ)*((l:ℝ)-1)*A*S/(2*(1/2)^2)≤(M:ℝ)⁻¹) := by
  let δ := inverseDust M
  let η := inverseNoise l M
  let H := inverseDepth l M r
  let A := inverseTailCap l M r
  let f := η/8
  let C := (⌈(30/f)^4⌉₊:ℝ)
  let D := ((r+1).choose 2+1:ℕ)
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have m1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have lp : 0<(l:ℝ) := by exact_mod_cast hl
  have l1 : (1:ℝ)≤l := by exact_mod_cast hl
  have mm : (4:ℝ)*((l:ℝ)+1)≤M := by exact_mod_cast hm
  have δp : 0<δ := inv_pos.mpr (sq_pos_of_pos mp)
  have δ1 : δ≤1 := inv_le_one_of_one_le₀ (by nlinarith only [m1,pow_nonneg (le_trans zero_le_one m1) 2])
  have ηp : 0<η := div_pos (sq_pos_of_pos δp) (mul_pos mp (sq_pos_of_pos lp))
  have η1 : η≤1 := by
    apply (div_le_iff₀ (mul_pos mp (sq_pos_of_pos lp))).mpr
    rw [one_mul]
    have q : δ^2≤1 := by nlinarith only [mul_le_mul δ1 δ1 δp.le zero_le_one]
    have z : (1:ℝ)≤(l:ℝ)^2 := by nlinarith only [l1,mul_le_mul l1 l1 zero_le_one lp.le]
    nlinarith only [q,mul_le_mul m1 z zero_le_one mp.le]
  have mh : M≤H := by dsimp only [H,inverseDepth]; omega
  have hd : D<H := by dsimp only [H,D,inverseDepth]; omega
  have hp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have fp : 0<f := by dsimp [f]; positivity
  have f1 : f<1 := by dsimp only [f]; linarith
  have C0 : 0≤C := Nat.cast_nonneg _
  have A0 : 0<A := by
    unfold A inverseTailCap
    exact lt_min (by positivity) (by positivity)
  have AA : A≤δ/(l:ℝ)^2 := min_le_left _ _
  have ca : A≤η/(32*(H:ℝ)*(C+1)) := by
    unfold A inverseTailCap
    push_cast
    exact min_le_right _ _
  have ee : 32*(H:ℝ)*(C+1)*A≤η := by
    have u := (le_div_iff₀ (by positivity : 0<32*(H:ℝ)*(C+1))).mp ca
    convert u using 1 <;> ring
  have hx : 2*(H:ℝ)*A≤η/8 := by
    have t : 0≤(H:ℝ)*C*A := by positivity
    have t' : 0≤(H:ℝ)*A := by positivity
    nlinarith only [ee,t,t']
  have hy : 2*(H:ℝ)*C*A≤η/8 := by
    have t : 0≤(H:ℝ)*C*A := by positivity
    have t' : 0≤(H:ℝ)*A := by positivity
    nlinarith only [ee,t,t']
  refine ⟨δp,ηp,η1,fp,f1,mh,hd,A0,AA,hx,hy,?_,?_⟩
  · intro h hh s ss
    have hp' : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
    have sp := δp.trans_le ss
    have dom : (D:ℝ)*(r:ℝ)/(δ*(M:ℝ)⁻¹)≤h := by
      apply (Nat.le_ceil _).trans
      have q : ⌈(D:ℝ)*(r:ℝ)/(δ*(M:ℝ)⁻¹)⌉₊≤h := by
        change M+D+1+⌈(D:ℝ)*(r:ℝ)/(δ*(M:ℝ)⁻¹)⌉₊≤h at hh
        omega
      exact_mod_cast q
    have u : (D:ℝ)*(r:ℝ)≤(h:ℝ)*(δ*(M:ℝ)⁻¹) :=
      (div_le_iff₀ (by positivity : 0<δ*(M:ℝ)⁻¹)).mp dom
    have t : ((D:ℝ)*(r:ℝ))/((h:ℝ)*s)≤(M:ℝ)⁻¹ := by
      apply (div_le_iff₀ (mul_pos hp' sp)).mpr
      have q : δ≤s := ss
      have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q hp'.le) (inv_nonneg.mpr mp.le)
      nlinarith only [u,v]
    refine ⟨t,?_⟩
    have p : 0<(s^2) := sq_pos_of_pos sp
    apply (div_le_iff₀ p).mpr
    have q := mul_le_mul ss ss δp.le sp.le
    have eq : (l:ℝ)^2*η=(M:ℝ)⁻¹*δ^2 := by
      dsimp only [η,inverseNoise,δ]
      field_simp [lp.ne',mp.ne']
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_two] using q) (inv_nonneg.mpr mp.le)
  · intro S Sp S1
    have step : (l:ℝ)*((l:ℝ)-1)*A*S≤δ := by
      have q : (l:ℝ)*((l:ℝ)-1)≤(l:ℝ)^2 := by nlinarith only [lp.le]
      have r : 0≤(l:ℝ)*((l:ℝ)-1) := mul_nonneg lp.le (sub_nonneg.mpr l1)
      calc
        _ ≤ (l:ℝ)*((l:ℝ)-1)*A := by
          simpa using mul_le_mul_of_nonneg_left S1 (mul_nonneg r A0.le)
        _ ≤ (l:ℝ)^2*A := mul_le_mul_of_nonneg_right q A0.le
        _ ≤ _ := by simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos lp)).mp AA
    have low : 2*((l:ℝ)+1)*δ≤(M:ℝ)⁻¹ := by
      have u : 2*((l:ℝ)+1)≤M := by linarith only [mm,l1]
      dsimp only [δ,inverseDust]
      rw [←div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos mp)).mpr
      simpa [pow_two,←mul_assoc,inv_mul_cancel₀ mp.ne'] using u
    change (l:ℝ)*δ/(1/2)+ (l:ℝ)*((l:ℝ)-1)*A*S/(2*(1/2)^2)≤(M:ℝ)⁻¹
    norm_num at *
    nlinarith only [step,low]

#print axioms inverse_cut_constants
end
end VolumePaper.FixedEnd
