import VolumePaper.PairEndFiniteFixedCyclicCorner
import VolumePaper.PairEndFixedCoreJensen

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Matrix Finset VolumePaper.Model
open scoped MatrixOrder
noncomputable section

/-- A single integral frame may be certified at all rational vertices of
a convex set of labelled group masses. -/
theorem fixed_weighted_corner {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ}
    (v : Fin (2+(m+1))→ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (total : ∑i : Fin (m+1),v (i.natAdd 2)=1)
    (X : FiveBox) (K : ℤ) (L : ι→Fin 3→ℚ) (core : Matrix (Fin 3) (Fin 3) ℤ)
    (chk : ∀s,FiveSpectral.coreCheckCorner (coreBox X) core (L s) K=true)
    (c : ι→ℝ) (c0 : ∀s,0≤c s) (ct : ∑s,c s=1)
    (bLo : realUnit X.base.b0≤v ((1:Fin 2).castAdd (m+1)))
    (hHi : v ((1:Fin 2).castAdd (m+1))/v ((0:Fin 2).castAdd (m+1))≤realUnit X.base.h1)
    (aLo : realUnit X.base.a0≤v ((0:Fin (m+1)).natAdd 2))
    (aHi : v ((0:Fin (m+1)).natAdd 2)≤realUnit X.base.a1)
    (caps : ∀i,(∑s,c s*(L s i:ℝ))≤∑j : Fin m,if j.val%3=i.val then v (j.succ.natAdd 2) else 0) :
    min (realUnit X.base.b0+(∑i : Fin (m+1),if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0)) (realUnit K)≤x v 2 := by
  classical
  let s₀ := Classical.choice (inferInstance : Nonempty ι)
  let V := normalizedIntegralCore core
  let b := realUnit X.base.b0
  let h := realUnit X.base.h1
  let A := realUnit X.base.a0
  let α := realUnit X.base.a1
  let heads : Fin 2→ℝ := ![b/h,b]
  let t i := ∑s,c s*(L s i:ℝ)
  have checked (s) := FiveSpectral.coreCheck_corner (coreBox X) core (L s) K (chk s)
  dsimp only [coreBox] at checked
  simp only [coreUnit] at checked
  obtain ⟨_,_,_,bp',hp',h1',A0',_,ab',_⟩ := of_decide_eq_true (chk s₀)
  have bp : 0<b := by dsimp only [b];rw [←coreUnit];exact_mod_cast bp'
  have hp : 0<h := by dsimp only [h];rw [←coreUnit];exact_mod_cast hp'
  have h1 : h≤1 := by dsimp only [h];rw [←coreUnit];exact_mod_cast h1'
  have Ap : 0≤A := by dsimp only [A];rw [←coreUnit];exact_mod_cast A0'
  have ab : α≤b := by dsimp only [α,b];rw [←coreUnit,←coreUnit];exact_mod_cast ab'
  have l0 (s i) : 0≤(L s i:ℝ) := by
    obtain ⟨_,_,_,_,_,_,_,lp,_,_⟩ := of_decide_eq_true (chk s)
    exact_mod_cast lp i
  have tp i : 0≤t i := sum_nonneg (fun s _=>mul_nonneg (c0 s) (l0 s i))
  apply fixed_cyclic_real_corner v vp order total X K t V bp hp h1 Ap ab tp (checked s₀).1 _ bLo hHi aLo aHi caps
  intro l
  let M := V.submatrix l.succAbove Fin.castSucc
  let u := fun i=>V (l.succAbove i) (Fin.last 2)
  let W := A • vecMulVec u u
  let cov (T : Fin 3→ℝ) := M⁻¹*(W+diagonal (T ∘ l.succAbove))*M⁻¹ᵀ
  let g (s : ι) (i : Fin 3) := (L s i:ℝ)
  have ww : W.PosSemidef := by
    let m : Matrix (Fin 2) (Fin 1) ℝ := fun i _=>u i
    have e : m*mᴴ=vecMulVec u u := by ext i j;simp [m,Matrix.mul_apply,vecMulVec_apply]
    dsimp only [W]
    rw [←e];exact (posSemidef_self_mul_conjTranspose m).smul Ap
  have ps (T : Fin 3→ℝ) (p : ∀i,0≤T i) : (cov T).PosSemidef :=
    (ww.add (posSemidef_diagonal_iff.mpr (fun _=>p _))).mul_mul_conjTranspose_same M⁻¹
  have cp i : 0<heads i := by fin_cases i <;> first | exact div_pos bp hp | exact bp
  have hb i : α≤heads i := by
    fin_cases i
    · exact ab.trans ((le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left h1 bp.le).trans_eq (mul_one _)))
    · exact ab
  have cross : (diagonal heads*diagonal heads-α • diagonal heads).PosSemidef := by
    rw [Matrix.diagonal_mul_diagonal,←diagonal_smul,diagonal_sub]
    exact posSemidef_diagonal_iff.mpr (fun i=>by
      change 0≤heads i*heads i-α*heads i
      nlinarith only [mul_nonneg (cp i).le (sub_nonneg.mpr (hb i))])
  have linear s : c s • cov (g s)=M⁻¹*(c s • (W+diagonal (g s ∘ l.succAbove)))*M⁻¹ᵀ := by
    simp only [cov,Matrix.mul_smul,Matrix.smul_mul]
  have diag : (∑s,c s • diagonal (g s ∘ l.succAbove))=diagonal (t ∘ l.succAbove) := by
    ext i j
    by_cases e : i=j <;> simp [e,Matrix.diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,t,g]
  have mix : ∑s,c s • cov (g s)=cov t := by
    simp only [linear,←Finset.sum_mul,←Finset.mul_sum,smul_add,sum_add_distrib,←sum_smul,ct,one_smul,diag,cov]
  have j := fixed_core_jensen c c0 ct (diagonal heads) (posDef_diagonal_iff.mpr cp) α cross
    (fun s=>cov (g s)) (fun s=>ps _ (l0 s)) (cov t) (ps _ tp) mix
  have lo (s) : realUnit K-1≤fixedCoreMerit (diagonal heads) (cov (g s)) α := by
    apply sub_le_iff_le_add.mpr
    simpa only [add_comm] using ((checked s).2 l).2
  have bound := sum_le_sum (s:=univ) (fun s _=>mul_le_mul_of_nonneg_left (lo s) (c0 s))
  rw [←sum_mul,ct,one_mul] at bound
  refine ⟨((checked s₀).2 l).1,?_⟩
  change realUnit K≤1+fixedCoreMerit (diagonal heads) (cov t) α
  linarith only [bound,j]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
