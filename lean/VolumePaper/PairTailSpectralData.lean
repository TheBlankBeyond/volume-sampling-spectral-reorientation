import VolumePaper.PairTailFull
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairTail
open Matrix Finset VolumePaper.Model
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The physical tail eigenvalues retain their positions in the spectrum. -/
def tailEv {n : ℕ} (ev : Fin n → ℝ) (k : Fin n) : ℝ := if 2 ≤ k.val then ev k else 0

def S₂ {n : ℕ} (ev : Fin n → ℝ) : ℝ := ∑ k, tailEv ev k

theorem pairtail_orient_entry {n : ℕ} (ev : Fin n → ℝ) (O : Square n) (i j : Fin n) :
    orientation ev O i j = ∑ k, (O i k * ev k)*O j k := by
  rw [orientation,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,transpose_apply]

theorem orientation_posDef {n : ℕ} (ev : Fin n → ℝ) (he : ∀ i, 0<ev i)
    (O : Square n) (ho : Orthogonal O) : (orientation ev O).PosDef := by
  have h := (Matrix.posDef_diagonal_iff.mpr he).conjTranspose_mul_mul_same (B := Oᵀ)
  apply h
  intro u v eq
  have hh := congrArg (fun w => O *ᵥ w) eq
  simpa only [mulVec_mulVec,show O*Oᵀ=1 from mul_eq_one_comm.mp ho,one_mulVec] using hh

theorem spectral_tail_data {n : ℕ} (hn : 3 ≤ n) (ev : Fin n → ℝ) (he : ∀ k, 0<ev k)
    (hs : Antitone ev) (O : Square n) (ho : Orthogonal O) :
    ∃ (U : RMat n 2) (D : Square 2) (T : Square n),
      orientation ev O = U*D*Uᵀ+T ∧ Parseval U ∧ Tᵀ=T ∧ T*U=0 ∧
      T.trace = S₂ ev ∧ 0 < T.trace ∧ (∀ i, 0≤T i i) ∧
      (∀ w, form T w w ≤ ev ⟨2, by omega⟩ * dot w w) := by
  classical
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let f : Fin 2 → Fin n := ![a,b]
  let U := O.submatrix id f
  let D := diagonal (fun k => ev (f k))
  let T := orientation (tailEv ev) O
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  have fi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have ht k : 0 ≤ tailEv ev k := by unfold tailEv; split <;> positivity [he k]
  have ts : T.PosSemidef := (posSemidef_diagonal_iff.mpr ht).mul_mul_conjTranspose_same O
  have htrace : T.trace = S₂ ev := by
    change (O*diagonal (tailEv ev)*Oᵀ).trace = _
    rw [trace_mul_comm,← Matrix.mul_assoc,show Oᵀ*O=1 from ho,one_mul]
    simp [S₂,Matrix.trace]
  have tpos : 0 < S₂ ev := by
    change 0 < ∑ k, tailEv ev k
    apply lt_of_lt_of_le (b := tailEv ev c)
    · simpa [tailEv,c] using he c
    · exact single_le_sum (fun k _ => ht k) (mem_univ c)
  have hdec : orientation ev O = U*D*Uᵀ+T := by
    ext i j
    let val := fun k => (O i k*ev k)*O j k
    let tv := fun k => (O i k*tailEv ev k)*O j k
    have splitval k : val k = (if k=a then val a else 0)+(if k=b then val b else 0)+tv k := by
      by_cases ha : k=a
      · subst k; simp [tv,val,tailEv,a,hab]
      by_cases hb : k=b
      · subst k; simp [tv,val,tailEv,b,ha]
      have hk : 2 ≤ k.val := by
        have h0 : k.val ≠ 0 := fun eq => ha (Fin.ext eq)
        have h1 : k.val ≠ 1 := fun eq => hb (Fin.ext eq)
        omega
      simp [tv,val,tailEv,hk,ha,hb]
    have eq := Finset.sum_congr (s₁ := univ) rfl (fun k _ => splitval k)
    simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true] at eq
    change (orientation ev O) i j = (U*D*Uᵀ) i j + (orientation (tailEv ev) O) i j
    rw [pairtail_orient_entry,pairtail_orient_entry,Matrix.mul_apply]
    simpa [U,D,f,Matrix.mul_diagonal,Fin.sum_univ_two,val,tv] using eq
  have pu : Parseval U := by
    ext i j
    have eq := congrArg (fun M : Square n => M (f i) (f j)) ho
    simpa [Matrix.mul_apply,Matrix.one_apply,U,fi.eq_iff] using eq
  have tu : T*U=0 := by
    have torig : T*O = O*diagonal (tailEv ev) := by
      change O*diagonal _*Oᵀ*O = _
      rw [Matrix.mul_assoc,show Oᵀ*O=1 from ho,mul_one]
    ext i j
    have eq := congrArg (fun M : Square n => M i (f j)) torig
    have tz : tailEv ev (f j)=0 := by fin_cases j <;> simp [f,a,b,tailEv]
    change (T*O) i (f j) = 0
    rw [torig,Matrix.mul_diagonal,tz,mul_zero]
  refine ⟨U,D,T,hdec,pu,ts.isHermitian,tu,htrace,htrace.symm ▸ tpos,fun _ => ts.diag_nonneg,?_⟩
  intro w
  let A := ev c
  have ha k : 0 ≤ A-tailEv ev k := by
    unfold tailEv; split
    · rename_i hk; exact sub_nonneg.mpr (hs (show c ≤ k from hk))
    · simpa [A] using (he c).le
  have psd : (orientation (fun k => A-tailEv ev k) O).PosSemidef :=
    (posSemidef_diagonal_iff.mpr ha).mul_mul_conjTranspose_same O
  have diff : orientation (fun k => A-tailEv ev k) O = A • (1 : Square n) - T := by
    have dd : diagonal (fun k => A-tailEv ev k) = A • (1 : Square n)-diagonal (tailEv ev) := by
      ext i j
      by_cases hij : i=j <;> simp [diagonal_apply,one_apply,hij]
    simp only [orientation,dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,show O*Oᵀ=1 from mul_eq_one_comm.mp ho,T]
  rw [diff] at psd
  have bound := psd.dotProduct_mulVec_nonneg w
  change 0 ≤ w ⬝ᵥ ((A • (1 : Square n)-T) *ᵥ w) at bound
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul] at bound
  have fw : form T w w = w ⬝ᵥ (T *ᵥ w) := by
    simp only [form,dotProduct,mulVec,Finset.mul_sum]
  rw [fw]
  exact sub_nonneg.mp bound

end VolumePaper.PairTail
