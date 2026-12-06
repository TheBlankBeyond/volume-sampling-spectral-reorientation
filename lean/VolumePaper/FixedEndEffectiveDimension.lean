import VolumePaper.FixedEndEffectiveOnsetPolynomial
import VolumePaper.FixedEndEffectiveLowerOnset

namespace VolumePaper.FixedEnd
open Finset Filter VolumePaper.Model
open scoped Topology Classical
noncomputable section

def boundedPhysicalTest (k R S n : ℕ) (c d : ℝ) : Prop :=
  (∃ (r : Fin (R+1)) (a : Fin r.val → ℝ) (y : ℝ),
    (∀ i,0<a i) ∧ polynomialPhysicalTest k n a c y) ∧
  (∃ (r : Fin (S+1)) (a : Fin r.val → ℝ) (x : ℝ),
    (∀ i,0<a i) ∧ polynomialPhysicalTest k n a x d)

theorem bounded_physical_test_sound {k : ℕ} (hk : 0<k) (R S n : ℕ) (c d : ℝ)
    (cert : boundedPhysicalTest k R S n c d) : ∀ N≥n,C N k<c ∧ C N (N-k)<d := by
  obtain ⟨⟨r,a,y,ap,hA⟩,⟨q,b,x,bp,hB⟩⟩ := cert
  have A := physical_onset_test_sound hk a ap c y ((polynomial_physical_test_iff n a ap c y).mp hA)
  have B := physical_onset_test_sound hk b bp x d ((polynomial_physical_test_iff n b bp x d).mp hB)
  exact fun N hn => ⟨(A N hn).1,(B N hn).2⟩

theorem bounded_physical_test_eventually {k : ℕ} (hk : 0<k) (R S : ℕ) (c d : ℝ)
    (dd : directInfimum k (Set.Iic R)<c) (di : inverseInfimum k (Set.Iic S)<d) :
    ∀ᶠ n : ℕ in atTop,boundedPhysicalTest k R S n c d := by
  have direct : ∃ (r : Fin (R+1)) (a : Fin r.val → ℝ), (∀ i,0<a i) ∧ directTrialAt a 1 k<c := by
    rcases (bounded_infimum_polynomial_cuts hk R c).1.mp dd with h|⟨r,a,hr,ha,_,h⟩
    · let r : Fin (R+1) := ⟨0,by omega⟩
      let a := fun _ : Fin r.val => (1:ℝ)
      refine ⟨r,a,fun _ => one_pos,?_⟩
      change directTrialAt (r:=0) a 1 k<c
      rwa [zero_rank_trial _ _ one_pos]
    · refine ⟨r,a,ha,?_⟩
      have z := (direct_polynomial_trial_iff hr hk a ha c).mpr h
      simpa only [direct_trial_scale a ha 1 one_pos,div_one] using z
  obtain ⟨r,a,ha,A⟩ := direct
  obtain ⟨q,b,hb,hB⟩ := (bounded_infimum_polynomial_cuts hk S d).2.mp di
  have B := (inverse_polynomial_trial_iff hk b hb d).mpr hB
  let y := inverseTrialAt a 1 k+1
  let x := directTrialAt b 1 k+1
  have ea := physical_onset_test_eventually a ha c y A (by dsimp [y]; linarith)
  have eb := physical_onset_test_eventually b hb x d (by dsimp [x]; linarith) B
  filter_upwards [ea,eb] with n an bn
  exact ⟨⟨r,a,y,ha,(polynomial_physical_test_iff n a ha c y).mpr an⟩,
    ⟨q,b,x,hb,(polynomial_physical_test_iff n b hb x d).mpr bn⟩⟩

/-- The graphs of the bounded infima are expressed by their finite
integer-polynomial cuts. -/
def directBoundedGraph (k R : ℕ) (g : ℝ) : Prop :=
  ∀ c : ℝ, g<c ↔ 1<c ∨ ∃ (r : Fin (R+1)) (a : Fin r.val → ℝ),0<r.val ∧
    (∀ i,0<a i) ∧ Antitone a ∧ directPolynomialTrial k a c

def inverseBoundedGraph (k S : ℕ) (g : ℝ) : Prop :=
  ∀ d : ℝ, g<d ↔ ∃ (r : Fin (S+1)) (a : Fin r.val → ℝ),(∀ i,0<a i) ∧ inversePolynomialTrial k a d

private theorem graph_iff (g h : ℝ) {Q : ℝ → Prop} (cut : ∀ c,h<c ↔ Q c) :
    (∀ c,g<c ↔ Q c) ↔ g=h := by
  constructor
  · intro gg
    rcases lt_trichotomy g h with e|eq|f
    · exact False.elim ((lt_irrefl h) ((cut h).mpr ((gg h).mp e)))
    · exact eq
    · exact False.elim ((lt_irrefl g) ((gg g).mpr ((cut g).mp f)))
  · rintro rfl
    exact cut

/-- A finite real-algebraic sentence with rational input data for each
candidate dimension. The rank choices and lower onset are explicit
natural-number functions of k and q. -/
def dimensionTest (k p q n : ℕ) : Prop :=
  let R := effectiveDirectCutoff k q
  let S := effectiveInverseCutoff k (effectiveWorkingSize k q)
  effectiveLowerOnset k q≤n ∧ ∃ g h : ℝ,directBoundedGraph k R g ∧ inverseBoundedGraph k S h ∧
    boundedPhysicalTest k R S n (g+(p:ℝ)/q) (h+(p:ℝ)/q)

/-- Every sufficiently large input passes this finite test. Every single
passing input controls all subsequent actual physical constants at the
requested positive rational tolerance. -/
theorem effective_dimension_test {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q) :
    (∀ᶠ n : ℕ in atTop, dimensionTest k p q n) ∧
    ∀ n,dimensionTest k p q n → ∀ N≥n,
      |C N k-directInfimum k (Set.Iic (effectiveDirectCutoff k q))|<(p:ℝ)/q ∧
      |C N (N-k)-inverseInfimum k (Set.Iic (effectiveInverseCutoff k (effectiveWorkingSize k q)))|<(p:ℝ)/q := by
  let R := effectiveDirectCutoff k q
  let S := effectiveInverseCutoff k (effectiveWorkingSize k q)
  let G := directInfimum k (Set.Iic R)
  let H := inverseInfimum k (Set.Iic S)
  have dg g : directBoundedGraph k R g ↔ g=G :=
    graph_iff g G (fun c => (bounded_infimum_polynomial_cuts hk R c).1)
  have ig g : inverseBoundedGraph k S g ↔ g=H :=
    graph_iff g H (fun c => (bounded_infimum_polynomial_cuts hk S c).2)
  have ep : 0<(p:ℝ)/q := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  constructor
  · filter_upwards [eventually_ge_atTop (effectiveLowerOnset k q),
      bounded_physical_test_eventually hk R S (G+(p:ℝ)/q) (H+(p:ℝ)/q)
        (lt_add_of_pos_right _ ep) (lt_add_of_pos_right _ ep)] with n size cert
    exact ⟨size,G,H,(dg G).mpr rfl,(ig H).mpr rfl,cert⟩
  · intro n test N nN
    obtain ⟨size,g,h,gr,hr,cert⟩ := test
    have lo := effective_physical_lower_cutoffs hk hp hq N (size.trans nN)
    rw [(dg g).mp gr,(ig h).mp hr] at cert
    have hi := bounded_physical_test_sound hk R S n _ _ cert N nN
    change G-(p:ℝ)/q<C N k ∧ H-(p:ℝ)/q<C N (N-k) at lo
    change |C N k-G|<(p:ℝ)/q ∧ |C N (N-k)-H|<(p:ℝ)/q
    exact ⟨abs_lt.mpr ⟨by linarith only [lo.1],by linarith only [hi.1]⟩,
      abs_lt.mpr ⟨by linarith only [lo.2],by linarith only [hi.2]⟩⟩

end
end VolumePaper.FixedEnd

