import VolumePaper.DetFourRank
import Mathlib.Data.Nat.Choose.Cast

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

theorem maximum_one {n : ℕ} (hn : 0<n) : maximum n 1 ≤ 1 := by
  obtain ⟨X,f,hX,hu,hat,_,_⟩ := maximum_equations (d:=1) (by decide) hn
  let p := mass X
  have he : ∑ i, (flatten p i ∅)^2 = energy 1 p := by
    have hm := sum_flatten (d:=1) (fun J => p J^2) ∅ (by simp)
    simpa [flatten,energy] using hm
  have hl : layer n 0 = {∅} := by ext; simp [layer]
  have hb := sum_mul_sq_le_sq_mul_sq univ f (fun i => flatten p i ∅)
  rw [he,show (∑ i, f i^2)=1 from hu,one_mul] at hb
  have hr : rayNumerator 1 p f = (∑ i, f i*flatten p i ∅)^2 := by simp [rayNumerator,hl,contract]
  change rayNumerator 1 p f = maximum n 1 * _ at hat
  rw [hr] at hat
  norm_num only [Nat.cast_one,one_mul] at hat
  rw [hat] at hb
  exact (mul_le_mul_iff_left₀ (show 0<energy 1 p from normalizer_pos X hX)).mp
    (by simpa using hb : maximum n 1 * energy 1 p ≤ 1*energy 1 p)

private theorem factor_step {n d : ℕ} (hd : 0<d) (hdn : d≤n)
    (D : ℝ) (hl : (d:ℝ)+1 ≤ D) (hu : (min (n+1) ((d+2).choose 2) : ℕ) ≤ D) :
    maximum (n+1) (d+1) ≤ maximum n d * (1-1/D) := by
  have hD : 0<D := (show 0<(d:ℝ)+1 by positivity).trans_le hl
  have h := maximum_step hd hdn D hl hu
  calc
    _ ≤ (maximum n d * (D-1))/D := by
      apply (le_div_iff₀ hD).mpr
      nlinarith only [h]
    _ = _ := by field_simp

/-- The extremal normalized one-slot Rayleigh value, telescoped at any
admissible split of the fixed-surplus rank recursion. -/
theorem maximum_split (k s d : ℕ) (hs : 1≤s) (hsd : s≤d) :
    maximum (k+d) d ≤ (((s:ℝ)+2)/(3*s))*(((k:ℝ)+s)/((k:ℝ)+d)) := by
  apply VolumePaper.split_rank_estimate (fun j => maximum (k+j) j) k s d hs hsd
  · apply maximum_one; omega
  · intro j hj _
    let D : ℝ := ((j:ℝ)+1)*((j:ℝ)+2)/2
    have hjr : 1≤(j:ℝ) := by exact_mod_cast hj
    have hl : (j:ℝ)+1≤D := by dsimp [D]; nlinarith [sq_nonneg (j:ℝ)]
    have hc : (((j+2).choose 2:ℕ):ℝ) = D := by rw [Nat.cast_choose_two]; push_cast; dsimp [D]; ring
    have hu : ((min ((k+j)+1) ((j+2).choose 2):ℕ):ℝ) ≤ D := by
      rw [←hc]; exact_mod_cast min_le_right _ _
    have he := factor_step (n:=k+j) (d:=j) (by omega) (by omega) D hl hu
    have hp : (0:ℝ)<(j:ℝ)+1 := by positivity
    have ht : (0:ℝ)<(j:ℝ)+2 := by positivity
    have hfac : 1/D=2/(((j:ℝ)+1)*((j:ℝ)+2)) := by dsimp [D]; field_simp
    simpa only [Nat.add_assoc,hfac] using he
  · intro j hj _
    have hj1 : 0<j := by omega
    let D : ℝ := (k:ℝ)+j+1
    have hl : (j:ℝ)+1≤D := by dsimp [D]; linarith [show 0≤(k:ℝ) by positivity]
    have hu : ((min ((k+j)+1) ((j+2).choose 2):ℕ):ℝ) ≤ D := by
      calc
        _ ≤ (((k+j)+1:ℕ):ℝ) := by exact_mod_cast min_le_left _ _
        _ = D := by push_cast; rfl
    exact factor_step (n:=k+j) hj1 (by omega) D hl hu

theorem mean_le_maximum {n d : ℕ} (hd : 0<d) (hdn : d≤n) (U : RMat n d) (hU : Parseval U) :
    samplingMean U ≤ (d:ℝ)*maximum n d*n := by
  have he := rayleigh_numerator d (mass U) (fun _ => 1)
  simp only [one_mul,mul_one] at he
  rw [samplingMean_eq_density U hU hd,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast hd) (normalizer_pos U hU))).mpr
  have hb := raw_homogeneous hd hdn U (fun _ => 1)
  simp [sizeSq] at hb
  rw [show energy d (mass U) = normalizer U from rfl] at hb
  nlinarith only [hb]

/-- The ordinary determinant-fourth mean bound, valid at every splitting
rank and for every physical Parseval frame. -/
theorem samplingMean_le {n d k : ℕ} (hn : n=d+k) (hd : 0<d) (s : ℕ)
    (hs : 1≤s) (hsd : s≤d) (U : RMat n d) (hU : Parseval U) :
    samplingMean U ≤ (d:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)) := by
  have hsr : 0<(s:ℝ) := by exact_mod_cast hs
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  have hn' : n=k+d := by omega
  have hnr : (n:ℝ)=(k:ℝ)+d := by exact_mod_cast hn'
  have hnd : 0<(k:ℝ)+d := by positivity
  have hm := maximum_split k s d hs hsd
  rw [←hn'] at hm
  calc
    _ ≤ (d:ℝ)*maximum n d*n := mean_le_maximum hd (by omega) U hU
    _ ≤ (d:ℝ)*((((s:ℝ)+2)/(3*s))*(((k:ℝ)+s)/((k:ℝ)+d)))*n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hdr.le) (by positivity)
    _ = _ := by rw [hnr]; field_simp

theorem bestBasis_le {n d k : ℕ} (hn : n=d+k) (hd : 0<d) (s : ℕ)
    (hs : 1≤s) (hsd : s≤d) :
    B n d ≤ (d:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)) := by
  unfold B
  obtain ⟨V,hV⟩ := ProjectorLimit.exists_parseval (show d≤n by omega)
  refine csSup_le ⟨_,V,hV,rfl⟩ ?_
  rintro _ ⟨U,hU,rfl⟩
  exact (basisCost_le_samplingMean U hU).trans (samplingMean_le hn hd s hs hsd U hU)

def splitRank (d k : ℕ) : ℕ := min d ⌊(1+Real.sqrt (1+8*(k:ℝ)))/2⌋₊

/-- Finite statement of manuscript theorem det4 at its specified splitting rank. -/
theorem det4 {n d k : ℕ} (hn : n=d+k) (hd : 0<d) (hk : 1≤k) (U : RMat n d) (hU : Parseval U) :
    let s := splitRank d k
    samplingMean U ≤ (d:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)) := by
  apply samplingMean_le hn hd
  · apply le_min hd
    apply (Nat.le_floor_iff' (by decide : (1:ℕ)≠0)).mpr
    have hroot := Real.sq_sqrt (show 0≤1+8*(k:ℝ) by positivity)
    have hsign := Real.sqrt_nonneg (1+8*(k:ℝ))
    have hkr : 1≤(k:ℝ) := by exact_mod_cast hk
    norm_num
    nlinarith
  · exact min_le_left _ _
  · exact hU

#print axioms det4
#print axioms bestBasis_le
end
end VolumePaper.DetFour

