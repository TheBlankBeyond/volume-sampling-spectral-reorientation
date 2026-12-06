import VolumePaper.FixedEndEffectiveTrialPolynomial
import VolumePaper.FixedEndUnrestrictedTheorem

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

private theorem determined_by_upper_cuts (x y : ℝ) (h : ∀ c,x<c ↔ y<c) : x=y := by
  rcases lt_trichotomy x y with hxy|eq|hyx
  · exact False.elim ((lt_irrefl y) ((h y).mp hxy))
  · exact eq
  · exact False.elim ((lt_irrefl x) ((h x).mpr hyx))

def directPolynomialTrial {r : ℕ} (k : ℕ) (a : Fin r → ℝ) (c : ℝ) : Prop :=
  ∃ (d : Fin r → ℝ) (g : ℝ), (∀ i,a i*d i=1) ∧
    (∀ t : ℝ,g<t ↔ boundedLawTrialCut ((r+1).choose 2) 1 (diagonal d) t
      (fun _ => directScorePolynomial (k:=k))) ∧
    (1+g)*unitCoefficientValue a k<c*unitCoefficientValue a (k+1)

def inversePolynomialTrial {r : ℕ} (k : ℕ) (a : Fin r → ℝ) (c : ℝ) : Prop :=
  ∃ (b : Fin r → ℝ) (g : ℝ), (∀ i,0≤b i ∧ (b i)^2=a i) ∧
    (if r=0 then g=(k:ℝ) else ∀ t : ℝ,g<t ↔ boundedLawTrialCut ((r+1).choose 2+1) 1 (diagonal b) t
      (fun _ => inverseScorePolynomial (k:=k))) ∧
    g*unitCoefficientValue a k<c*((k:ℝ)*unitCoefficientValue a (k-1))

theorem direct_polynomial_trial_iff {r k : ℕ} (hr : 0<r) (hk : 0<k)
    (a : Fin r → ℝ) (ha : ∀ i,0<a i) (c : ℝ) :
    directTrial a k<c ↔ directPolynomialTrial k a c := by
  let b := fun i => Real.sqrt (a i)
  have hb i : 0≤b i ∧ (b i)^2=a i := ⟨Real.sqrt_nonneg _,Real.sq_sqrt (ha i).le⟩
  have vpos : 0<unitCoefficientValue a (k+1) := by
    rw [unit_coefficient_polynomial]; exact mul_pos (by positivity) (trial_coefficient_positive a ha 1 one_pos _)
  have equiv (d : Fin r → ℝ) (hd : ∀ i,a i*d i=1) (t : ℝ) :
      (extendedDesign k (diagonal d)).toReal<t ↔ boundedLawTrialCut ((r+1).choose 2) 1 (diagonal d) t
        (fun _ => directScorePolynomial (k:=k)) := by
    have pos i : 0<d i := by
      rw [←inv_eq_of_mul_eq_one_right (hd i)]
      exact inv_pos.mpr (ha i)
    exact (ordinary_game_polynomial_cuts hr (diagonal d) 1 (posDef_diagonal_iff.mpr pos) 1 one_pos t).1
  constructor
  · intro lt
    let d := fun i => (a i)⁻¹
    have hd i : a i*d i=1 := mul_inv_cancel₀ (ha i).ne'
    rw [(unit_polynomial_trial_formulas hk a ha d b hd hb).1,div_lt_iff₀ vpos] at lt
    exact ⟨d,_,hd,equiv d hd,lt⟩
  · rintro ⟨d,g,hd,cut,lt⟩
    have eq := determined_by_upper_cuts g (extendedDesign k (diagonal d)).toReal
      (fun t => (cut t).trans (equiv d hd t).symm)
    rw [(unit_polynomial_trial_formulas hk a ha d b hd hb).1,div_lt_iff₀ vpos,←eq]
    exact lt

theorem inverse_polynomial_trial_iff {r k : ℕ} (hk : 0<k) (a : Fin r → ℝ) (ha : ∀ i,0<a i) (c : ℝ) :
    inverseTrialAt a 1 k<c ↔ inversePolynomialTrial k a c := by
  let d := fun i => (a i)⁻¹
  have hd i : a i*d i=1 := mul_inv_cancel₀ (ha i).ne'
  have vpos : 0<(k:ℝ)*unitCoefficientValue a (k-1) := by
    rw [unit_coefficient_polynomial]
    exact mul_pos (by exact_mod_cast hk) (mul_pos (by positivity) (trial_coefficient_positive a ha 1 one_pos _))
  have equiv (b : Fin r → ℝ) (g : ℝ) :
      (if r=0 then g=(k:ℝ) else ∀ t : ℝ,g<t ↔ boundedLawTrialCut ((r+1).choose 2+1) 1 (diagonal b) t
        (fun _ => inverseScorePolynomial (k:=k))) ↔ g=inverseGame k 1 (diagonal b) := by
    by_cases h : r=0
    · subst r
      simp [zero_rank_inverse_game k 1 one_pos]
    · rw [if_neg h]
      have out t := (ordinary_game_polynomial_cuts (k:=k) (Nat.pos_of_ne_zero h) (1:Square r) (diagonal b) Matrix.PosDef.one 1 one_pos t).2
      exact ⟨fun cuts => determined_by_upper_cuts _ _ (fun t => (cuts t).trans (out t).symm),
        fun eq t => eq ▸ out t⟩
  constructor
  · intro lt
    let b := fun i => Real.sqrt (a i)
    have hb i : 0≤b i ∧ (b i)^2=a i := ⟨Real.sqrt_nonneg _,Real.sq_sqrt (ha i).le⟩
    rw [(unit_polynomial_trial_formulas hk a ha d b hd hb).2,div_lt_iff₀ vpos] at lt
    exact ⟨b,_,hb,(equiv b _).mpr rfl,lt⟩
  · rintro ⟨b,g,hb,cut,lt⟩
    rw [(unit_polynomial_trial_formulas hk a ha d b hd hb).2,div_lt_iff₀ vpos,←(equiv b g).mp cut]
    exact lt

/-- Both finite-rank variational infima are specified by strict cuts over
a finite choice of rank and finitely many real variables, integer-polynomial
equalities and inequalities. The rank-zero trials are included. -/
theorem bounded_infimum_polynomial_cuts {k : ℕ} (hk : 0<k) (R : ℕ) (c : ℝ) :
    (directInfimum k (Set.Iic R)<c ↔
      1<c ∨ ∃ (r : Fin (R+1)) (a : Fin r.val → ℝ),0<r.val ∧ (∀ i,0<a i) ∧ Antitone a ∧ directPolynomialTrial k a c) ∧
    (inverseInfimum k (Set.Iic R)<c ↔
      ∃ (r : Fin (R+1)) (a : Fin r.val → ℝ),(∀ i,0<a i) ∧ inversePolynomialTrial k a c) := by
  constructor
  · constructor
    · intro lt
      obtain ⟨z,hz,hc⟩ := exists_lt_of_csInf_lt (s:=directTrialValues k (Set.Iic R)) ⟨1,Or.inl rfl⟩ lt
      rcases hz with rfl|⟨r,a,fit,pos,ha,ord,rfl⟩
      · exact Or.inl hc
      · exact Or.inr ⟨⟨r,Nat.lt_succ_of_le fit⟩,a,pos,ha,ord,(direct_polynomial_trial_iff pos hk a ha c).mp hc⟩
    · rintro (hc|⟨r,a,pos,ha,ord,cert⟩)
      · exact (directInfimum_bounds k _).2.1.trans_lt hc
      · have low : directInfimum k (Set.Iic R)≤directTrial a k := csInf_le (directInfimum_bounds k _).2.2
          (Or.inr ⟨r.val,a,Nat.le_of_lt_succ r.isLt,pos,ha,ord,rfl⟩)
        exact low.trans_lt ((direct_polynomial_trial_iff pos hk a ha c).mpr cert)
  · constructor
    · intro lt
      have ne : (inverseTrialValues k (Set.Iic R)).Nonempty :=
        ⟨_,0,fun _ => 1,1,Nat.zero_le _,fun _ => one_pos,one_pos,rfl⟩
      obtain ⟨_,⟨r,a,s,fit,ha,hs,rfl⟩,hc⟩ := exists_lt_of_csInf_lt ne lt
      rw [inverse_trial_scale a ha s hs hk] at hc
      let A i := a i/s
      have pos i : 0<A i := div_pos (ha i) hs
      exact ⟨⟨r,Nat.lt_succ_of_le fit⟩,A,pos,(inverse_polynomial_trial_iff hk A pos c).mp hc⟩
    · rintro ⟨r,a,ha,cert⟩
      exact (inverse_infimum_le_trial hk (Set.Iic R) (show r.val∈Set.Iic R from Nat.le_of_lt_succ r.isLt) a ha 1 one_pos).trans_lt
        ((inverse_polynomial_trial_iff hk a ha c).mpr cert)

end
end VolumePaper.FixedEnd

