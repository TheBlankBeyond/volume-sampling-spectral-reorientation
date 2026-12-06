import VolumePaper.DesignWhitening

namespace VolumePaper.Design
open VolumePaper.Model Matrix Finset Set
open scoped BigOperators
noncomputable section

def designValues (d : ℕ) : Set ℝ :=
  {x | ∃ (m : ℕ) (p : Fin m → ℝ) (V : RMat m d), Isotropic p V ∧ x=basisCost V}

/-- The supremum over finite isotropic support laws. Basis costs are
equivalently their nonsingular tuple minima by tupleCosts_eq_physicalCosts. -/
def beta (d : ℕ) : ℝ := sSup (designValues d)

theorem uniform_law {n d : ℕ} (hn : 0<n) (U : RMat n d) (hU : Parseval U) :
    Isotropic (fun _ : Fin n => (n:ℝ)⁻¹) (Real.sqrt n • U) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  refine ⟨fun _ => inv_pos.mpr hp, ?_, ?_⟩
  · simp [nsmul_eq_mul,hp.ne']
  · rw [moment_gram,transpose_smul]
    have he : diagonal (fun _ : Fin n => (n:ℝ)⁻¹) = (n:ℝ)⁻¹ • (1 : Square n) := by
      ext i j
      by_cases hij : i=j <;> simp [hij]
    have hleft : (Real.sqrt n • Uᵀ) * ((n:ℝ)⁻¹ • (1 : Square n)) =
        ((n:ℝ)⁻¹ * Real.sqrt n) • Uᵀ := by
      rw [Matrix.mul_smul,Matrix.mul_one,smul_smul]
    rw [he,hleft,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show Uᵀ*U=1 from hU]
    have eq : ((n:ℝ)⁻¹*Real.sqrt (n:ℝ))*Real.sqrt (n:ℝ)=1 := by
      have h := Real.sq_sqrt hp.le
      field_simp [hp.ne']
      nlinarith
    rw [eq,one_smul]

theorem designValues_nonempty (d : ℕ) : (designValues d).Nonempty := by
  obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (by omega : d≤d+1)
  refine ⟨_,d+1,fun _ => ((d+1:ℕ):ℝ)⁻¹,Real.sqrt (d+1:ℕ) • U, ?_,rfl⟩
  exact uniform_law (by omega) U hU

private theorem basisCost_zero_rank {m : ℕ} (V : RMat m 0) : basisCost V=0 := by
  change sInf (physicalCosts V)=0
  rw [←tupleCosts_eq_physicalCosts]
  have he : tupleCosts V = {0} := by
    ext z
    simp only [tupleCosts, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨f,_,rfl⟩
      simp [Matrix.trace]
    · intro hz
      refine ⟨Fin.elim0, ?_, ?_⟩
      · simp
      · simpa [Matrix.trace] using hz
  rw [he, csInf_singleton]

private theorem beta_zero : beta 0=0 := by
  have he : designValues 0={0} := by
    have hn := designValues_nonempty 0
    obtain ⟨r,m,p,V,h,hr⟩ := hn
    ext x
    constructor
    · rintro ⟨m',p',V',_,rfl⟩
      exact basisCost_zero_rank V'
    · rintro (rfl : x=0)
      exact ⟨m,p,V,h,(basisCost_zero_rank V).symm⟩
  rw [beta,he, csSup_singleton]

theorem designValues_bddAbove (d : ℕ) : BddAbove (designValues d) := by
  by_cases hd : 0<d
  · let c := (Real.sqrt (d+1:ℕ)-Real.sqrt d)^2
    have hc : 0<c := sq_pos_of_pos (sub_pos.mpr
      (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (by omega : d<d+1))))
    refine ⟨B (d+1) d / c,?_⟩
    rintro _ ⟨m,p,V,hV,rfl⟩
    exact (le_div_iff₀ hc).2 (by rw [mul_comm]; exact isotropic_basis_bound hd (by omega) hV)
  · have h0 : d=0 := by omega
    subst d
    refine ⟨0,?_⟩
    rintro _ ⟨m,p,V,_,rfl⟩
    exact (basisCost_zero_rank V).le

/-- Both sides of the manuscript's comparison, with the exact lower constant. -/
theorem design_round {n d : ℕ} (hnd : d<n) :
    (Real.sqrt n-Real.sqrt d)^2 * beta d ≤ B n d ∧ B n d ≤ (n:ℝ)*beta d := by
  by_cases hd : 0<d
  · let c := (Real.sqrt n-Real.sqrt d)^2
    have hc : 0<c := sq_pos_of_pos
      (sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hnd)))
    have hn : 0<n := by omega
    have hnp : 0<(n:ℝ) := by exact_mod_cast hn
    have glow : beta d ≤ B n d / c := by
      unfold beta
      apply csSup_le (designValues_nonempty d)
      rintro _ ⟨m,p,V,h,rfl⟩
      exact (le_div_iff₀ hc).2 (by rw [mul_comm]; exact isotropic_basis_bound hd hnd h)
    refine ⟨by rw [mul_comm]; exact (le_div_iff₀ hc).1 glow,?_⟩
    unfold B
    apply csSup_le
    · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval hnd.le
      exact ⟨_,U,hU,rfl⟩
    · rintro _ ⟨U,hU,rfl⟩
      have hl := le_csSup (designValues_bddAbove d)
        ⟨n,_,Real.sqrt n • U,uniform_law hn U hU,rfl⟩
      rw [basisCost_scale U (Real.sqrt_pos.2 hnp).ne', Real.sq_sqrt hnp.le,←div_eq_inv_mul] at hl
      rw [mul_comm]
      exact (div_le_iff₀ hnp).1 hl
  · have h0 : d=0 := by omega
    subst d
    have hB : B n 0=0 := by
      unfold B
      have he : {r | ∃ U : RMat n 0, Parseval U ∧ r=basisCost U}={0} := by
        ext x
        constructor
        · rintro ⟨U,_,rfl⟩
          exact basisCost_zero_rank U
        · rintro (rfl : x=0)
          obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (Nat.zero_le n)
          exact ⟨U,hU,(basisCost_zero_rank U).symm⟩
      rw [he,csSup_singleton]
    rw [hB,beta_zero]
    simp

end
end VolumePaper.Design
