import VolumePaper.FixedEndInverseGame
import VolumePaper.PairEndCounts

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- Positive integer replication for arbitrary tiny support masses. Taking
ceilings after reserving one slot per type yields a uniform one-sided bound. -/
theorem inverse_positive_bin_counts {m h : ℕ} (hm : 0<m) (size : m<h)
    (p : Fin m → ℝ) (hp : ∀ i,0<p i) (sum : ∑ i,p i=1) :
    ∃ b : Fin m → ℕ,(∑ i,b i)=h ∧ (∀ i,0<b i) ∧
      ∀ i,((h:ℝ)-m)*p i≤(b i:ℝ) := by
  let H := (h:ℝ)-m
  have Hp : 0<H := sub_pos.mpr (by exact_mod_cast size)
  let a (i : Fin m) := ⌈H*p i⌉₊
  have lo i : H*p i≤(a i:ℝ) := Nat.le_ceil _
  have hi i : (a i:ℝ)≤H*p i+1 := (Nat.ceil_lt_add_one (mul_nonneg Hp.le (hp i).le)).le
  have tot : (∑ i,a i)≤h := by
    have X := sum_le_sum (s:=univ) (fun i _ => hi i)
    rw [sum_add_distrib,←Finset.mul_sum,sum,mul_one] at X
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at X
    have z : ∑ i,(a i:ℝ)≤h := by dsimp [H] at X; linarith only [X]
    exact_mod_cast z
  let first : Fin m := ⟨0,hm⟩
  let b (i : Fin m) := a i+(if i=first then h-∑ j,a j else 0)
  have up i : a i≤b i := Nat.le_add_right _ _
  refine ⟨b,?_,?_,?_⟩
  · simp [b,sum_add_distrib,Nat.add_sub_of_le tot]
  · intro i
    have q : 0<(a i:ℝ) := (mul_pos Hp (hp i)).trans_le (lo i)
    exact (show 0<a i by exact_mod_cast q).trans_le (up i)
  · intro i
    exact (lo i).trans (by exact_mod_cast up i)

/-- Scaling the individual row informations by at most 1/c loses at most
(1−c)r/s in the inverse game, including k<r. -/
theorem inverse_word_attenuation_lower {m r k : ℕ} (s : ℝ) (hs : 0<s) (B : Square r)
    (W : RMat m r) (f : Fin k → Fin m) (d : Fin m → ℝ) (c : ℝ) (hc : 0<c)
    (h1 : c≤1) (weight : ∀ j,c*(d j)^2≤1) :
    inverseRidge s B (W.submatrix f id)-(1-c)*((r:ℝ)/s)≤
      inverseRidge s B (Matrix.submatrix (fun j a => d j*W j a) f id) := by
  let h (j : Fin m) := (wordCount f j:ℝ)
  let g (j : Fin m) := (wordCount f j:ℝ)*(d j)^2
  let D := s • (1 : Square r)
  let V := W*B
  have pd : D.PosDef := Matrix.PosDef.one.smul hs
  have gg (j) : 0≤g j := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have cmp j : c*g j≤h j := by
    have X := mul_le_mul_of_nonneg_left (weight j) (Nat.cast_nonneg (α:=ℝ) (wordCount f j))
    dsimp only [g,h]
    linarith only [show c*((wordCount f j:ℝ)*(d j)^2)=(wordCount f j:ℝ)*(c*(d j)^2) by ring,X]
  have lower := signal_trace_scale D pd V g h gg c hc h1 cmp
  let K := D+Vᵀ*diagonal h*V
  have ps := (posSemidef_diagonal_iff.mpr (fun j => Nat.cast_nonneg (α:=ℝ) (wordCount f j))).conjTranspose_mul_mul_same V
  have kpd : K.PosDef := pd.add_posSemidef ps
  have bound := PairEnd.trace_inv_antitone K D kpd pd (by simpa [K,h] using ps)
  rw [show D=s • (1 : Square r) from rfl,inv_smul_real _ hs.ne' (by simp),inv_one,
    trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at bound
  have h0 : W=Matrix.of (fun i j => (1:ℝ)*W i j) := by ext i j; simp
  have orig := inverse_ridge_word s hs B W (fun _ => 1) f
  simp only [one_pow,mul_one,one_mul] at orig
  rw [orig,inverse_ridge_word _ hs]
  change ((k:ℝ)-r)/s+K⁻¹.trace-(1-c)*((r:ℝ)/s)≤((k:ℝ)-r)/s+_
  have bound' : K⁻¹.trace≤(r:ℝ)/s := by simpa only [div_eq_inv_mul] using bound
  have gap := mul_le_mul_of_nonneg_left bound' (sub_nonneg.mpr h1)
  change c*K⁻¹.trace≤_ at lower
  linarith only [lower,gap]

end
end VolumePaper.FixedEnd

