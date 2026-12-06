import VolumePaper.FixedEndFormulaFinite
import VolumePaper.FixedEndEffectiveCuts

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model NamedIntegerTerm NamedRealFormula
open scoped BigOperators
set_option maxHeartbeats 1200000

noncomputable def modePolynomial {n r k : ℕ} (inverse : Bool) (f : Fin k→Fin n) : TrialPolynomial n r :=
  if inverse then inverseScorePolynomial f else directScorePolynomial f

def wordFormula {V : Type} {n r k : ℕ} (inverse : Bool) (f : Fin k→Fin n) (t : NamedIntegerTerm V)
    (p : Fin n→NamedIntegerTerm V) (a : Fin r→NamedIntegerTerm V)
    (X : Matrix (Fin n) (Fin r) (NamedIntegerTerm V)) : NamedRealFormula V :=
  let e : TrialVariable n r→NamedIntegerTerm V
    | .threshold => t | .ridge => .c 1 | .probability i => p i | .row i j => X i j
    | .parameter i j => if i=j then a i else .c 0
  let score := if inverse then inverseScoreTerm (r:=r) f else directScoreTerm f
  less (.c 0) (score.subst e)

theorem word_formula_holds {V : Type} {n r k : ℕ} (v : V→ℝ) (inverse : Bool) (f : Fin k→Fin n) (t : NamedIntegerTerm V)
    (p : Fin n→NamedIntegerTerm V) (a : Fin r→NamedIntegerTerm V) (X : Matrix (Fin n) (Fin r) (NamedIntegerTerm V)) :
    holds v (wordFormula inverse f t p a X) ↔ 0<trialEvaluation (t.value v) 1 (diagonal (fun i => (a i).value v))
      (X.map (value v)) (fun i => (p i).value v) (modePolynomial inverse f) := by
  let env := trialEnvironment (t.value v) 1 (diagonal (fun i => (a i).value v)) (X.map (value v)) (fun i => (p i).value v)
  have e : (fun j : TrialVariable n r => (match j with
      | .threshold => t | .ridge => .c 1 | .probability i => p i | .row i j => X i j
      | .parameter i j => if i=j then a i else .c 0).value v)=env := by
    funext j
    cases j with
    | parameter i j => by_cases h : i=j <;> simp [h,env,trialEnvironment,Matrix.diagonal_apply,value]
    | _ => simp [env,trialEnvironment,value,Matrix.map_apply]
  cases inverse <;> simp only [wordFormula,holds_less,value,Int.cast_zero,value_subst,modePolynomial,
    Bool.false_eq_true,if_false,if_true,e,←direct_score_term_denotes,←inverse_score_term_denotes,trialEvaluation,trial_term_eval] <;> rfl

def frameConstraint {V : Type} {n r : ℕ} (X : Matrix (Fin n) (Fin r) (NamedIntegerTerm V)) : NamedRealFormula V :=
  allFin r (fun i => allFin r (fun j => equal (NamedIntegerTerm.sum n (fun l => .mul (X l i) (X l j)))
    (.c (if i=j then n else 0)) ))

theorem frame_constraint_holds {V : Type} {n r : ℕ} (v : V→ℝ) (X : Matrix (Fin n) (Fin r) (NamedIntegerTerm V))
    (t s : ℝ) (P : Square r) (p : Fin n→ℝ) :
    holds v (frameConstraint X) ↔ ∀ i j,trialEvaluation t s P (X.map (value v)) p (framePolynomial n r i j)=0 := by
  simp only [frameConstraint,holds_allFin,holds_equal,value_sum,value]
  simp only [framePolynomial,trialEvaluation,map_sub,map_sum,map_mul,eval₂Hom_X',trialEnvironment,
    apply_ite,map_natCast,map_zero,Matrix.map_apply,sub_eq_zero]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : i=j <;> simp [h,sub_eq_zero]

def lawConstraint {V : Type} {n r : ℕ} (p : Fin n→NamedIntegerTerm V)
    (X : Matrix (Fin n) (Fin r) (NamedIntegerTerm V)) : NamedRealFormula V :=
  .both (allFin n (fun i => less (.c 0) (p i))) (.both (equal (NamedIntegerTerm.sum n p) (.c 1))
    (allFin r (fun i => allFin r (fun j => equal (NamedIntegerTerm.sum n (fun l => .mul (.mul (p l) (X l i)) (X l j)))
      (.c (if i=j then 1 else 0))))))

theorem law_constraint_holds {V : Type} {n r : ℕ} (v : V→ℝ) (p : Fin n→NamedIntegerTerm V)
    (X : Matrix (Fin n) (Fin r) (NamedIntegerTerm V)) (t s : ℝ) (P : Square r) :
    let ev := trialEvaluation t s P (X.map (value v)) (fun i => (p i).value v)
    holds v (lawConstraint p X) ↔ (∀ i,0<ev (MvPolynomial.X (.probability i))) ∧
      ev (∑ i : Fin n,MvPolynomial.X (.probability i))=1 ∧ ∀ i j,ev (isotropyPolynomial n r i j)=0 := by
  simp only [lawConstraint,holds,holds_allFin,holds_less,holds_equal,value_sum,value,Int.cast_zero,Int.cast_one]
  simp only [isotropyPolynomial,trialEvaluation,map_sub,map_sum,map_mul,eval₂Hom_X',trialEnvironment,
    apply_ite,map_one,map_zero,Matrix.map_apply,sub_eq_zero]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : i=j <;> simp [h,sub_eq_zero]

def frameGameFormula {V : Type} {r : ℕ} (n k : ℕ) (inverse : Bool) (a : Fin r→NamedIntegerTerm V)
    (c : NamedIntegerTerm V) : NamedRealFormula V :=
  exOn Unit (.both (less (varA ()) c.up) (allOn (Fin n×Fin r)
    (let X : Matrix (Fin n) (Fin r) _ := fun i j => varA (i,j)
     impl (frameConstraint X) (anyType (Fin k→Fin n) (fun f =>
       if (∀ i j,f i=f j→i=j) then wordFormula inverse f (varA ()).up (fun _ => .c 0)
         (fun i => (a i).up.up) X else .truth false)))))

theorem frame_game_formula_holds {V : Type} {r : ℕ} (v : V→ℝ) (n k : ℕ) (inverse : Bool)
    (a : Fin r→NamedIntegerTerm V) (c : NamedIntegerTerm V) :
    holds v (frameGameFormula n k inverse a c) ↔ frameTrialCut (k:=k) n 1
      (diagonal (fun i => (a i).value v)) (c.value v) (modePolynomial inverse) := by
  let A := diagonal (fun i => (a i).value v)
  let p := fun _ : Fin n => (0:ℝ)
  let X : Matrix (Fin n) (Fin r) (NamedIntegerTerm ((Fin n×Fin r)⊕(Unit⊕V))) := fun i j => varA (i,j)
  have body (t : Unit→ℝ) (Y : Fin n×Fin r→ℝ) :
      (holds (Sum.elim Y (Sum.elim t v)) (frameConstraint X)) ↔
        ∀ i j,trialEvaluation (t ()) 1 A (fun i j => Y (i,j)) p (framePolynomial n r i j)=0 :=
    frame_constraint_holds (Sum.elim Y (Sum.elim t v)) X (t ()) 1 A p
  have obs (t : Unit→ℝ) (Y : Fin n×Fin r→ℝ) (f : Fin k→Fin n) : 
      holds (Sum.elim Y (Sum.elim t v)) (wordFormula inverse f (varA ()).up (fun _ => .c 0)
        (fun i => (a i).up.up) X) ↔
      0<trialEvaluation (t ()) 1 A (fun i j => Y (i,j)) p (modePolynomial inverse f) := by
    rw [word_formula_holds]
    simp only [value_up,value_varA,value,Int.cast_zero]
    rfl
  simp only [frameGameFormula,holds_exOn,holds,holds_less,value_varA,value_up,holds_allOn,holds_impl,holds_anyType,frameTrialCut]
  constructor
  · rintro ⟨t,tc,all⟩
    refine ⟨t (),tc,fun Y hy => ?_⟩
    obtain ⟨f,hf⟩ := all (fun p => Y p.1 p.2) ((body t _).mpr hy)
    split at hf
    next inj =>
      refine ⟨⟨f,fun _ _ e => inj _ _ e⟩,?_⟩
      exact (obs t (fun p => Y p.1 p.2) f).mp hf
    next h => change false=true at hf; cases hf
  · rintro ⟨t,tc,all⟩
    refine ⟨fun _ => t,tc,fun Y hy => ?_⟩
    obtain ⟨f,hf⟩ := all (fun i j => Y (i,j)) ((body _ Y).mp hy)
    refine ⟨f,?_⟩
    rw [if_pos (fun _ _ e => f.injective e)]
    exact (obs (fun _ => t) Y f).mpr hf

def lawGameFormula {V : Type} {r : ℕ} (d k : ℕ) (inverse : Bool) (a : Fin r→NamedIntegerTerm V)
    (c : NamedIntegerTerm V) : NamedRealFormula V :=
  exOn Unit (.both (less (varA ()) c.up) (allFin (d+1) (fun m =>
    allOn (Fin m.val ⊕ (Fin m.val×Fin r))
      (let p := fun i : Fin m.val => varA (Sum.inl i)
       let X : Matrix (Fin m.val) (Fin r) _ := fun i j => varA (Sum.inr (i,j))
       impl (lawConstraint p X) (anyType (Fin k→Fin m.val) (fun f =>
         wordFormula inverse f (varA ()).up p (fun i => (a i).up.up) X))))))

theorem law_game_formula_holds {V : Type} {r : ℕ} (v : V→ℝ) (d k : ℕ) (inverse : Bool)
    (a : Fin r→NamedIntegerTerm V) (c : NamedIntegerTerm V) :
    holds v (lawGameFormula d k inverse a c) ↔ boundedLawTrialCut (k:=k) d 1
      (diagonal (fun i => (a i).value v)) (c.value v) (fun _ => modePolynomial inverse) := by
  let A := diagonal (fun i => (a i).value v)
  let row (m : Fin (d+1)) : Matrix (Fin m.val) (Fin r) (NamedIntegerTerm ((Fin m.val⊕(Fin m.val×Fin r))⊕(Unit⊕V))) :=
    fun i j => varA (Sum.inr (i,j))
  let prob (m : Fin (d+1)) (i : Fin m.val) : NamedIntegerTerm ((Fin m.val⊕(Fin m.val×Fin r))⊕(Unit⊕V)) :=
    varA (Sum.inl i)
  have body (t : Unit→ℝ) (m : Fin (d+1)) (w : (Fin m.val⊕(Fin m.val×Fin r))→ℝ) :=
    law_constraint_holds (Sum.elim w (Sum.elim t v)) (prob m) (row m) (t ()) 1 A
  have obs (t : Unit→ℝ) (m : Fin (d+1)) (w : (Fin m.val⊕(Fin m.val×Fin r))→ℝ) (f : Fin k→Fin m.val) :
      holds (Sum.elim w (Sum.elim t v)) (wordFormula inverse f (varA ()).up (prob m)
        (fun i => (a i).up.up) (row m)) ↔
      0<trialEvaluation (t ()) 1 A (fun i j => w (.inr (i,j))) (fun i => w (.inl i)) (modePolynomial inverse f) := by
    rw [word_formula_holds]
    simp only [value_up,value_varA,value,Int.cast_zero]
    rfl
  simp only [lawGameFormula,holds_exOn,holds,holds_less,value_varA,value_up,holds_allFin,holds_allOn,holds_impl,holds_anyType,boundedLawTrialCut]
  constructor
  · rintro ⟨t,tc,all⟩
    refine ⟨t (),tc,fun m p X hy => ?_⟩
    let w := Sum.elim p (fun q : Fin m.val×Fin r => X q.1 q.2)
    obtain ⟨f,hf⟩ := all m w ((body t m w).mpr hy)
    refine ⟨f,?_⟩
    exact (obs t m w f).mp hf
  · rintro ⟨t,tc,all⟩
    refine ⟨fun _ => t,tc,fun m w hy => ?_⟩
    obtain ⟨f,hf⟩ := all m (fun i => w (.inl i)) (fun i j => w (.inr (i,j)))
      ((body (fun _ => t) m w).mp hy)
    refine ⟨f,?_⟩
    exact (obs (fun _ => t) m w f).mpr hf

end VolumePaper.FixedEnd

