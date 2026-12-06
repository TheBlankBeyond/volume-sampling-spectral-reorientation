import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Algebraic.Defs

namespace VolumePaper.FixedEnd
open Filter Polynomial
open scoped Topology

/-- A univariate quantifier-free sign condition over the integer
polynomial ring. This is the output language needed for RCF
elimination of a single remaining free coordinate. -/
inductive IntPolynomialSign
  | lt0 : ℤ[X] → IntPolynomialSign
  | eq0 : ℤ[X] → IntPolynomialSign
  | not : IntPolynomialSign → IntPolynomialSign
  | and : IntPolynomialSign → IntPolynomialSign → IntPolynomialSign

def IntPolynomialSign.holds : IntPolynomialSign → ℝ → Prop
  | .lt0 p,x => aeval x p<0
  | .eq0 p,x => aeval x p=0
  | .not s,x => ¬s.holds x
  | .and s t,x => s.holds x ∧ t.holds x

private theorem eval_int_poly_continuous (p : ℤ[X]) : Continuous (fun x : ℝ => aeval x p) := by
  simp only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
  exact (p.map (algebraMap ℤ ℝ)).continuous

/-- Every quantifier-free integer-polynomial sign condition is locally
constant at a transcendental real point. -/
theorem IntPolynomialSign.locally_constant_of_transcendental (S : IntPolynomialSign) (x : ℝ)
    (hx : ¬IsAlgebraic ℤ x) : ∀ᶠ y : ℝ in 𝓝 x,S.holds y↔S.holds x := by
  have nz (p : ℤ[X]) (hp : p≠0) : aeval x p≠0 := fun zero => hx ⟨p,hp,zero⟩
  induction S with
  | lt0 p =>
    change ∀ᶠ y : ℝ in 𝓝 x, aeval y p<0 ↔ aeval x p<0
    by_cases hp : p=0
    · simp [hp]
    · rcases lt_or_gt_of_ne (nz p hp) with low|high
      · filter_upwards [(eval_int_poly_continuous p).continuousAt.tendsto.eventually_lt_const low] with y hy
        exact iff_of_true hy low
      · filter_upwards [(eval_int_poly_continuous p).continuousAt.tendsto.eventually_const_lt high] with y hy
        exact iff_of_false hy.not_gt high.not_gt
  | eq0 p =>
    change ∀ᶠ y : ℝ in 𝓝 x, aeval y p=0 ↔ aeval x p=0
    by_cases hp : p=0
    · simp [hp]
    · exact ((eval_int_poly_continuous p).continuousAt.eventually_ne (nz p hp)).mono (fun y hy => iff_of_false hy (nz p hp))
  | not s ih =>
    exact ih.mono (fun _ h => not_congr h)
  | and s t ihs iht =>
    exact (ihs.and iht).mono (fun _ h => and_congr h.1 h.2)

/-- The unique point defined by a univariate quantifier-free integer
polynomial condition is algebraic. No decision oracle is assumed here. -/
theorem IntPolynomialSign.algebraic_of_unique (S : IntPolynomialSign) (x : ℝ)
    (hx : S.holds x) (uniq : ∀ y,S.holds y → y=x) : IsAlgebraic ℤ x := by
  by_contra ht
  have near := (S.locally_constant_of_transcendental x ht).mono (fun _ h => h.mpr hx)
  obtain ⟨e,ep,ball⟩ := Metric.mem_nhds_iff.mp near
  have x' : x+e/2∈Metric.ball x e := by
    rw [Metric.mem_ball,Real.dist_eq]
    have eq : x+e/2-x=e/2 := by ring
    rw [eq,abs_of_pos (by positivity)]
    linarith only [ep]
  have q := uniq _ (ball x')
  linarith only [q,ep]

/-- When a quantifier-free univariate condition has any real solution,
it also has an algebraic real solution. At a transcendental point a
rational witness suffices. -/
theorem IntPolynomialSign.algebraic_witness (S : IntPolynomialSign) (h : ∃ x : ℝ,S.holds x) :
    ∃ x : ℝ,S.holds x ∧ IsAlgebraic ℤ x := by
  obtain ⟨x,hx⟩ := h
  by_cases ht : IsAlgebraic ℤ x
  · exact ⟨x,hx,ht⟩
  have near := (S.locally_constant_of_transcendental x ht).mono (fun _ h => h.mpr hx)
  obtain ⟨e,ep,ball⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show x-e<x+e by linarith)
  have inside : (q:ℝ)∈Metric.ball x e := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [l,u]
  refine ⟨q,ball inside,?_⟩
  refine ⟨(C (q.den:ℤ))*X-C q.num,?_ ,?_⟩
  · intro k
    have eq := congrArg (fun p : ℤ[X] => p.coeff 1) k
    simp only [coeff_sub,coeff_C_mul_X,if_true,coeff_C,one_ne_zero,if_false,sub_zero,coeff_zero] at eq
    exact (Nat.ne_of_gt q.den_pos) (by exact_mod_cast eq)
  · have eq := Rat.num_div_den q
    have e' : (q:ℝ)=(q.num:ℝ)/(q.den:ℝ) := by exact_mod_cast eq.symm
    simp only [map_sub,map_mul,aeval_C,aeval_X]
    push_cast
    rw [e']
    have d : (q.den:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt q.den_pos)
    field_simp [d]
    change (q.num:ℝ)-(q.num:ℝ)=0
    exact sub_self _

/-- Algebraic coordinates can be chosen successively when the indicated
one-coordinate projection after an algebraic prefix has been eliminated
to an integer-polynomial sign formula. This lemma does not supply that
elimination step. -/
theorem algebraic_vector_of_eliminated_fibers {n : ℕ} (P : (Fin n→ℝ)→Prop)
    (some : ∃ u,P u)
    (fibers : ∀ (j : Fin n) (u : Fin n→ℝ),
      (∀ i : Fin n,i.val<j.val → IsAlgebraic ℤ (u i)) →
      ∃ S : IntPolynomialSign,∀ t,
        S.holds t ↔ ∃ v : Fin n→ℝ,P v ∧
          (∀ i : Fin n,i.val<j.val → v i=u i) ∧ v j=t) :
    ∃ v : Fin n→ℝ,P v ∧ ∀ j,IsAlgebraic ℤ (v j) := by
  have step (m : ℕ) : m≤n → ∃ v : Fin n→ℝ,P v ∧ ∀ j : Fin n,j.val<m → IsAlgebraic ℤ (v j) := by
    induction m with
    | zero =>
      intro _
      obtain ⟨u,hu⟩ := some
      exact ⟨u,hu,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      intro le
      obtain ⟨u,up,ua⟩ := ih (by omega)
      let j : Fin n := ⟨m,by omega⟩
      obtain ⟨S,e⟩ := fibers j u ua
      have sat : S.holds (u j) := (e _).mpr ⟨u,up,fun _ _ => rfl,rfl⟩
      obtain ⟨t,st,al⟩ := S.algebraic_witness ⟨_,sat⟩
      obtain ⟨v,vp,ve,eq⟩ := (e t).mp st
      refine ⟨v,vp,fun i il => ?_⟩
      by_cases h : i.val<m
      · rw [ve i h]
        exact ua i h
      · have jj : i=j := Fin.ext (by dsimp [j]; omega)
        rwa [jj,eq]
  obtain ⟨v,vp,a⟩ := step n le_rfl
  exact ⟨v,vp,fun i => a i i.isLt⟩

/-- An algebraic real coordinate can itself be fixed by an integer
polynomial sign formula, using rational isolating endpoints. -/
theorem integer_sign_formula_isolates_algebraic (x : ℝ) (hx : IsAlgebraic ℤ x) :
    ∃ S : IntPolynomialSign,∀ y,S.holds y ↔ y=x := by
  obtain ⟨p,p0,root⟩ := hx
  let q := p.map (algebraMap ℤ ℝ)
  have q0 : q≠0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℝ).injective_int).mpr p0
  let A := {y : ℝ | q.IsRoot y ∧ y≠x}
  have af : A.Finite := q.finite_setOf_isRoot q0 |>.subset (fun _ h => h.1)
  have xA : x∈Aᶜ := fun h => h.2 rfl
  obtain ⟨δ,δp,ball⟩ := Metric.mem_nhds_iff.mp (af.isClosed.isOpen_compl.mem_nhds xA)
  obtain ⟨l,ll,lu⟩ := exists_rat_btwn (show x-δ<x by linarith)
  obtain ⟨u,ul,uu⟩ := exists_rat_btwn (show x<x+δ by linarith)
  let L : ℤ[X] := C l.num-C (l.den:ℤ)*X
  let U : ℤ[X] := C (u.den:ℤ)*X-C u.num
  have lower (y : ℝ) : aeval y L<0 ↔ (l:ℝ)<y := by
    have den : 0<(l.den:ℝ) := by exact_mod_cast l.den_pos
    have r : (l:ℝ)=(l.num:ℝ)/(l.den:ℝ) := by exact_mod_cast (Rat.num_div_den l).symm
    rw [r,div_lt_iff₀ den]
    simp only [L,map_sub,map_mul,aeval_C,aeval_X]
    change (l.num:ℝ)-(l.den:ℝ)*y<0 ↔ (l.num:ℝ)<y*(l.den:ℝ)
    rw [sub_lt_zero,mul_comm (l.den:ℝ)]
  have upper (y : ℝ) : aeval y U<0 ↔ y<(u:ℝ) := by
    have den : 0<(u.den:ℝ) := by exact_mod_cast u.den_pos
    have r : (u:ℝ)=(u.num:ℝ)/(u.den:ℝ) := by exact_mod_cast (Rat.num_div_den u).symm
    rw [r,lt_div_iff₀ den]
    simp only [U,map_sub,map_mul,aeval_C,aeval_X]
    change (u.den:ℝ)*y-(u.num:ℝ)<0 ↔ y*(u.den:ℝ)<(u.num:ℝ)
    rw [sub_lt_zero,mul_comm (u.den:ℝ)]
  refine ⟨.and (.eq0 p) (.and (.lt0 L) (.lt0 U)),fun y => ?_⟩
  change (aeval y p=0 ∧ aeval y L<0 ∧ aeval y U<0) ↔ y=x
  rw [lower,upper]
  constructor
  · rintro ⟨g,low,high⟩
    have ar : y∈Metric.ball x δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [low,high,ll,uu]
    by_contra z
    have hy : q.IsRoot y := by
      simpa only [q,Polynomial.IsRoot,Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map] using g
    exact ball ar ⟨hy,z⟩
  · rintro rfl
    exact ⟨root,lu,ul⟩

#print axioms IntPolynomialSign.algebraic_of_unique
#print axioms IntPolynomialSign.algebraic_witness
#print axioms algebraic_vector_of_eliminated_fibers
#print axioms integer_sign_formula_isolates_algebraic

end VolumePaper.FixedEnd
