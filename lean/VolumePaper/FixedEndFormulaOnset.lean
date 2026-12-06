import VolumePaper.FixedEndFormulaTrials
import VolumePaper.FixedEndEffectiveOnsetPolynomial

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model NamedIntegerTerm NamedRealFormula

private def coefCheck (j : ℕ) (h E Eprev : NamedIntegerTerm V) (b : ℕ) : NamedRealFormula V :=
  if 2≤j then le Eprev (.mul (.c 2) (.mul (.mul h (.c b)) E))
  else le (.c 0) (.mul (.mul h (.c b)) E)

private theorem coef_check_means (v : V→ℝ) (j : ℕ) (h E Eprev : NamedIntegerTerm V) (b : ℕ) :
    holds v (coefCheck j h E Eprev b) ↔ (if 2≤j then Eprev.value v/2 else 0)≤h.value v*b*E.value v := by
  by_cases yes : 2≤j
  · simp only [coefCheck,if_pos yes,holds_le,value,Int.cast_ofNat,Int.cast_natCast,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    rw [mul_comm (2:ℝ)]
  · simp [coefCheck,yes,value]

private def onsetCore {V : Type} {r : ℕ} (k n : ℕ) (a d b : Fin r→NamedIntegerTerm V)
    (h T U tau c g : NamedIntegerTerm V) (E : ℕ→NamedIntegerTerm V) : NamedRealFormula V :=
  let Z : NamedIntegerTerm V := .c 0
  let O : NamedIntegerTerm V := .c 1
  let oneMinus := .add O (.neg h)
  .both (allFin r (fun i => equal (.mul (a i) (d i)) O)) (
  .both (allFin r (fun i => .both (le Z (b i)) (equal (.mul (b i) (b i)) (a i)))) (
  .both (less Z h) (.both (less h O) (
  .both (le (.c r) (.mul h (.c (n-r:ℕ)))) (
  .both (allFin r (fun i => le O (.mul (.mul h (.c (n-r:ℕ))) (a i)))) (
  .both (le (.add (.c k) (.neg O)) (.mul h (.c n))) (
  .both (.both (coefCheck (k+1) h (E (k+1)) (E ((k+1)-2)) (n-r))
      (coefCheck (k-1) h (E (k-1)) (E ((k-1)-2)) (n-r))) (
  .both (.both (frameGameFormula n k false d (.mul tau T)) (frameGameFormula n k true b (.mul tau U))) (
  .both (less (.mul (.add O (.mul (.add O h) T)) (E k))
        (.mul c (.mul (.add (.c k) O) (.mul oneMinus (E (k+1))))))
        (less (.mul U (E k)) (.mul g (.mul (.mul (.mul oneMinus oneMinus) oneMinus) (E (k-1))))))))))))))

private def onsetMeaning {r : ℕ} (k n : ℕ) (a d b : Fin r→ℝ) (h T U tau c g : ℝ) (E : ℕ→ℝ) : Prop :=
  (∀ i,a i*d i=1) ∧ (∀ i,0≤b i ∧ (b i)^2=a i) ∧ 0<h ∧ h<1 ∧
  (r:ℝ)≤h*(n-r:ℕ) ∧ (∀ i,1≤h*(n-r:ℕ)*a i) ∧ (k:ℝ)-1≤h*n ∧
  (∀ j∈({k+1,k-1} : Finset ℕ),(if 2≤j then E (j-2)/2 else 0)≤h*(n-r:ℕ)*E j) ∧
  (frameTrialCut (k:=k) n 1 (diagonal d) (tau*T) directScorePolynomial ∧
    frameTrialCut (k:=k) n 1 (diagonal b) (tau*U) inverseScorePolynomial) ∧
  (1+(1+h)*T)*E k<c*(((k:ℝ)+1)*((1-h)*E (k+1))) ∧ U*E k<g*((1-h)^3*E (k-1))

private theorem onset_core_means {V : Type} {r : ℕ} (v : V→ℝ) (k n : ℕ) (a d b : Fin r→NamedIntegerTerm V)
    (h T U tau c g : NamedIntegerTerm V) (E : ℕ→NamedIntegerTerm V) :
    holds v (onsetCore k n a d b h T U tau c g E) ↔ onsetMeaning k n (fun i => (a i).value v)
      (fun i => (d i).value v) (fun i => (b i).value v) (h.value v) (T.value v) (U.value v) (tau.value v) (c.value v) (g.value v)
      (fun j => (E j).value v) := by
  simp only [onsetCore,onsetMeaning,holds,holds_allFin,holds_equal,holds_le,holds_less,value,coef_check_means,
    frame_game_formula_holds,modePolynomial,Bool.false_eq_true,if_false,if_true,Int.cast_zero,Int.cast_one,Int.cast_natCast,
    Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,pow_succ,pow_zero,one_mul,sub_eq_add_neg] <;> rfl

private abbrev OnsetAux (r k : ℕ) := (Fin r⊕Fin r)⊕(Fin 4⊕Fin (k+2))

private def checkedCoefficient {V : Type} {k : ℕ} (a : Fin (k+2)→NamedIntegerTerm V) (j : ℕ) : NamedIntegerTerm V :=
  if z : j<k+2 then a ⟨j,z⟩ else .c 0

def physicalOnsetFormula {V : Type} {r : ℕ} (k n : ℕ) (a : Fin r→NamedIntegerTerm V) (c g : NamedIntegerTerm V) : NamedRealFormula V :=
  .both (.truth (decide (r<n ∧ k<n ∧ (r+1).choose 2<n))) (exOn (OnsetAux r k) (
    let v := fun i : Fin r => varA (Sum.inl (Sum.inl i))
    let b := fun i : Fin r => varA (Sum.inl (Sum.inr i))
    let s := fun j : Fin 4 => varA (Sum.inr (Sum.inl j))
    let coeff := fun j : Fin (k+2) => varA (Sum.inr (Sum.inr j))
    let A := fun i => (a i).up
    .both (allFin (k+2) (fun j => equal (.mul (coeff j) (.c j.val.factorial)) (unitCoefficientTerm A j.val)))
      (.both (equal (.mul (s 3) (.c n)) (.add (.c n) (.neg (.c ((r+1).choose 2)))))
        (onsetCore k n A v b (s 0) (s 1) (s 2) (s 3) c.up g.up (checkedCoefficient coeff)))))

private theorem onset_meaning_coefficients {r : ℕ} (k n : ℕ) (a d b : Fin r→ℝ) (h T U tau c g : ℝ) (E E' : ℕ→ℝ)
    (same : ∀ j,j<k+2 → E j=E' j) : onsetMeaning k n a d b h T U tau c g E ↔ onsetMeaning k n a d b h T U tau c g E' := by
  have f1 (j : ℕ) (hj : j∈({k+1,k-1} : Finset ℕ)) : j<k+2 := by
    simp only [mem_insert,mem_singleton] at hj
    omega
  have cf : (∀ j∈({k+1,k-1} : Finset ℕ),(if 2≤j then E (j-2)/2 else 0)≤h*(n-r:ℕ)*E j) ↔
      ∀ j∈({k+1,k-1} : Finset ℕ),(if 2≤j then E' (j-2)/2 else 0)≤h*(n-r:ℕ)*E' j := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have z := f1 j hj
    rw [same j z,same (j-2) (by omega)]
  simp only [onsetMeaning,cf,same k (by omega),same (k+1) (by omega),same (k-1) (by omega)]

theorem physical_onset_formula_holds {V : Type} {r : ℕ} (env : V→ℝ) (k n : ℕ) (a : Fin r→NamedIntegerTerm V)
    (c g : NamedIntegerTerm V) :
    holds env (physicalOnsetFormula k n a c g) ↔ polynomialPhysicalTest k n (fun i => (a i).value env) (c.value env) (g.value env) := by
  let A := fun i => (a i).value env
  let coeff := normalizedUnitCoefficient A
  let tau := 1-(((r+1).choose 2:ℕ):ℝ)/n
  have eqCoef (j : ℕ) (x : ℝ) : x*(j.factorial:ℝ)=unitCoefficientValue A j ↔ x=coeff j := by
    symm
    exact eq_div_iff (by positivity : (j.factorial:ℝ)≠0)
  have eqTau (z : ℝ) (nn : 0<n) : z*(n:ℝ)=(n:ℝ)-((r+1).choose 2:ℕ) ↔ z=tau := by
    have nz : (n:ℝ)≠0 := by exact_mod_cast nn.ne'
    dsimp [tau]
    rw [show 1-(((r+1).choose 2:ℕ):ℝ)/n=((n:ℝ)-((r+1).choose 2:ℕ))/n by field_simp]
    exact (eq_div_iff nz).symm
  let E := fun (f : Fin (k+2)→ℝ) (j : ℕ) => if h : j<k+2 then f ⟨j,h⟩ else 0
  have evalE (w : OnsetAux r k→ℝ) :
      (fun j => (checkedCoefficient (fun q : Fin (k+2) => varA (Sum.inr (Sum.inr q))) j).value (Sum.elim w env))=
        E (fun q => w (.inr (.inr q))) := by
    funext j
    by_cases yes : j<k+2 <;> simp [checkedCoefficient,E,yes,value]
  simp only [physicalOnsetFormula,holds,decide_eq_true_eq,holds_exOn,holds_allFin,holds_equal,value,value_varA,
    value_up,Int.cast_natCast,unit_coefficient_term_value,onset_core_means,evalE,←sub_eq_add_neg]
  change ((_ ∧ _ ∧ _) ∧ ∃ w : OnsetAux r k→ℝ, _ ∧ _ ∧ _) ↔
    r<n ∧ k<n ∧ (r+1).choose 2<n ∧ ∃ (v b : Fin r→ℝ) (h T U : ℝ),
      onsetMeaning k n A v b h T U tau (c.value env) (g.value env) coeff
  constructor
  · rintro ⟨⟨rn,kn,room⟩,w,eqs,et,core⟩
    have ee : ∀ j,j<k+2 → E (fun q => w (.inr (.inr q))) j=coeff j := by
      intro j hj
      simpa [E,hj] using (eqCoef j _).mp (eqs ⟨j,hj⟩)
    have t := (eqTau _ (by omega)).mp et
    rw [t] at core
    exact ⟨rn,kn,room,_,_,_,_,_,(onset_meaning_coefficients _ _ _ _ _ _ _ _ _ _ _ _ _ ee).mp core⟩
  · rintro ⟨rn,kn,room,v,b,h,T,U,core⟩
    let w : OnsetAux r k→ℝ := Sum.elim (Sum.elim v b) (Sum.elim ![h,T,U,tau] (fun j => coeff j.val))
    refine ⟨⟨rn,kn,room⟩,w,fun j => (eqCoef j.val _).mpr rfl,(eqTau _ (by omega)).mpr rfl,?_⟩
    apply (onset_meaning_coefficients k n A v b h T U tau _ _ _ coeff ?_).mpr core
    intro j hj
    simp [E,hj,w]

end VolumePaper.FixedEnd

