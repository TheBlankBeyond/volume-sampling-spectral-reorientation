import VolumePaper.FixedEndIntegerRationalExpr

namespace VolumePaper.FixedEnd
open Finset MvPolynomial
open scoped BigOperators

/-- Polynomial syntax is natural with respect to ring homomorphisms. -/
theorem IntegerPolynomialExpr.eval_hom {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    {n : ℕ} (a : Fin n→R) (p : IntegerPolynomialExpr n) :
    f (p.eval a)=p.eval (fun j => f (a j)) := by
  induction p with
  | constant z => exact map_intCast f z
  | «variable» i => rfl
  | add p q hp hq => simp only [IntegerPolynomialExpr.eval,map_add,hp,hq]
  | neg p hp => simp only [IntegerPolynomialExpr.eval,map_neg,hp]
  | mul p q hp hq => simp only [IntegerPolynomialExpr.eval,map_mul,hp,hq]

/-- The executable moment expression evaluated on the elementary symmetric
functions of any finite vector returns its actual power sum. -/
theorem integer_power_sum_expr_roots {K : Type*} [CommRing K] {n : ℕ} (m : ℕ) (v : Fin n→K) :
    (integerPowerSumExpr n m).eval (fun i : Fin n => (univ.val.map v).esymm (i.val+1))=∑ j,v j^m := by
  let Xv := fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ)
  let E := fun i : Fin n => esymm (Fin n) ℤ (i.val+1)
  let F := eval₂Hom C E
  have H : F ((integerPowerSumExpr n m).eval Xv)=psum (Fin n) ℤ m := by
    dsimp only [Xv,F,E]
    rw [integerPowerSumExpr_eval,integerPowerSum_eval]
  rw [IntegerPolynomialExpr.eval_hom] at H
  have HE : (integerPowerSumExpr n m).eval E=psum (Fin n) ℤ m := by
    simpa only [F,Xv,eval₂Hom_X'] using H
  let g := (aeval (R:=ℤ) v).toRingHom
  have h := congrArg g HE
  change g ((integerPowerSumExpr n m).eval E)=g (psum (Fin n) ℤ m) at h
  rw [IntegerPolynomialExpr.eval_hom] at h
  have ge (j : Fin n) : g (E j)=(univ.val.map v).esymm (j.val+1) :=
    aeval_esymm_eq_multiset_esymm (Fin n) ℤ (j.val+1) v
  have gv (j : Fin n) : g (X j)=v j := aeval_X _ _
  simpa only [ge,psum,map_sum,map_pow,gv] using h

namespace IntegerRationalExpr
variable {m : ℕ}

def addList (L : List (IntegerRationalExpr m)) : IntegerRationalExpr m := L.foldr add (poly (.constant 0))

theorem add_list_valid_eval {K : Type*} [Field K] (v : Fin m→K) (L : List (IntegerRationalExpr m))
    (h : ∀ a∈L,a.valid v) : (addList L).valid v ∧ (addList L).eval v=(L.map (eval v)).sum := by
  induction L with
  | nil => simp [addList,IntegerPolynomialExpr.eval]
  | cons a L ih =>
    obtain ⟨va,vl⟩ := List.forall_mem_cons.mp h
    obtain ⟨vv,ee⟩ := ih vl
    exact ⟨(valid_add _ _ _).mpr ⟨va,vv⟩,(eval_add _ _ _ va vv).trans (congrArg (a.eval v+·) ee)⟩

/-- Signed normalized coefficients used as elementary symmetric coordinates
on the degree-n stratum P_n ≠ 0. -/
def rootCoefficientExpr (n : ℕ) (P : ℕ→IntegerRationalExpr m) (l : Fin n) : IntegerRationalExpr m :=
  ((poly (.constant ((-1)^(l.val+1)))).mul (P (n-(l.val+1)))).div (P n)

theorem root_coefficient_expr_valid_eval {K : Type*} [Field K] (v : Fin m→K) (n : ℕ)
    (P : ℕ→IntegerRationalExpr m) (hp : ∀ j≤n,(P j).valid v) (hn : (P n).eval v≠0) (l : Fin n) :
    (rootCoefficientExpr n P l).valid v ∧ (rootCoefficientExpr n P l).eval v=
      (-1)^(l.val+1)*(P (n-(l.val+1))).eval v/(P n).eval v := by
  constructor
  · exact (valid_div _ _ _).mpr ⟨(valid_mul _ _ _).mpr ⟨valid_poly _ _,hp _ (Nat.sub_le ..)⟩,hp n le_rfl,hn⟩
  · simp [rootCoefficientExpr,IntegerPolynomialExpr.eval]

/-- The division-safe finite Hermite entry. All matrix dimensions, polynomial
coefficient loops and Newton exponents are natural-number data. -/
def hermiteEntryExpr (n d : ℕ) (P Q : ℕ→IntegerRationalExpr m) (i j : Fin n) : IntegerRationalExpr m :=
  addList ((List.finRange d).map (fun k => (Q k.val).mul
    (substitute (rootCoefficientExpr n P) (integerPowerSumExpr n (k.val+i.val+j.val)))))

theorem hermite_entry_expr_valid_eval {K : Type*} [Field K] (v : Fin m→K) (n d : ℕ)
    (P Q : ℕ→IntegerRationalExpr m) (hp : ∀ j≤n,(P j).valid v)
    (hn : (P n).eval v≠0) (hq : ∀ j<d,(Q j).valid v) (i j : Fin n) :
    (hermiteEntryExpr n d P Q i j).valid v ∧ (hermiteEntryExpr n d P Q i j).eval v=
      ∑ k : Fin d, (Q k.val).eval v * (integerPowerSumExpr n (k.val+i.val+j.val)).eval
        (fun l : Fin n => (-1)^(l.val+1)*(P (n-(l.val+1))).eval v/(P n).eval v) := by
  let u := rootCoefficientExpr n P
  have good l := root_coefficient_expr_valid_eval v n P hp hn l
  let a (k : Fin d) := (Q k.val).mul (substitute u (integerPowerSumExpr n (k.val+i.val+j.val)))
  have info (k : Fin d) := substitute_valid_eval v u (fun l => (good l).1) (integerPowerSumExpr n (k.val+i.val+j.val))
  have valid (k : Fin d) : (a k).valid v := (valid_mul _ _ _).mpr ⟨hq _ k.isLt,(info k).1⟩
  have al : ∀ b∈(List.finRange d).map a,b.valid v := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact valid k
  have ag := add_list_valid_eval v _ al
  refine ⟨ag.1,ag.2.trans ?_⟩
  rw [List.map_map,show List.finRange d=List.ofFn (fun k : Fin d => k) by rfl,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro k _
  change (a k).eval v=_
  rw [show (a k).eval v=(Q k.val).eval v*(substitute u (integerPowerSumExpr n (k.val+i.val+j.val))).eval v from eval_mul _ _ _,(info k).2]
  congr 2
  exact funext (fun l => (good l).2)

/-- A representation of the roots by n elements immediately identifies the
entry with the actual finite weighted moments, with multiplicities. -/
theorem hermite_entry_expr_root_moments {K : Type*} [Field K] (v : Fin m→K) (n d : ℕ)
    (P Q : ℕ→IntegerRationalExpr m) (hp : ∀ j≤n,(P j).valid v)
    (hn : (P n).eval v≠0) (hq : ∀ j<d,(Q j).valid v) (z : Fin n→K)
    (hr : ∀ l : Fin n,(-1)^(l.val+1)*(P (n-(l.val+1))).eval v/(P n).eval v=
      (univ.val.map z).esymm (l.val+1)) (i j : Fin n) :
    (hermiteEntryExpr n d P Q i j).eval v=
      ∑ k : Fin d,(Q k.val).eval v * ∑ b : Fin n,z b^(k.val+i.val+j.val) := by
  rw [(hermite_entry_expr_valid_eval v n d P Q hp hn hq i j).2]
  simp only [hr,integer_power_sum_expr_roots]

/-- Rational expressions can be checked in a splitting field while the
parameters, guards and resulting matrix remain in the original field. -/
theorem eval_map {K L : Type*} [Field K] [Field L] (f : K→+*L) (v : Fin m→K)
    (x : IntegerRationalExpr m) : f (x.eval v)=x.eval (fun j => f (v j)) := by
  simp only [eval,map_div₀,IntegerPolynomialExpr.eval_hom]

theorem valid_map {K L : Type*} [Field K] [Field L] (f : K→+*L) (v : Fin m→K)
    (x : IntegerRationalExpr m) : x.valid (fun j => f (v j)) ↔ x.valid v := by
  simp only [valid_iff_polynomials,←IntegerPolynomialExpr.eval_hom f v,map_ne_zero_iff f f.injective]

theorem hermite_entry_expr_splitting_field {K L : Type*} [Field K] [Field L] (f : K→+*L)
    (v : Fin m→K) (n d : ℕ) (P Q : ℕ→IntegerRationalExpr m) (hp : ∀ j≤n,(P j).valid v)
    (hn : (P n).eval v≠0) (hq : ∀ j<d,(Q j).valid v) (z : Fin n→L)
    (hr : ∀ l : Fin n, f ((-1)^(l.val+1)*(P (n-(l.val+1))).eval v/(P n).eval v)=
      (univ.val.map z).esymm (l.val+1)) (i j : Fin n) :
    f ((hermiteEntryExpr n d P Q i j).eval v)=
      ∑ k : Fin d,f ((Q k.val).eval v) * ∑ b : Fin n,z b^(k.val+i.val+j.val) := by
  let u := fun i => f (v i)
  have p j hj : (P j).valid u := (valid_map f v _).mpr (hp _ hj)
  have q j hj : (Q j).valid u := (valid_map f v _).mpr (hq _ hj)
  have pn : (P n).eval u≠0 := by rw [←eval_map f v]; exact (map_ne_zero_iff f f.injective).mpr hn
  have r (l : Fin n) : (-1)^(l.val+1)*(P (n-(l.val+1))).eval u/(P n).eval u=(univ.val.map z).esymm (l.val+1) := by
    simpa only [map_div₀,map_mul,map_pow,map_neg,map_one,eval_map,u] using hr l
  rw [eval_map f v]
  simpa only [eval_map,u] using hermite_entry_expr_root_moments u n d P Q p pn q z r i j

end IntegerRationalExpr
end VolumePaper.FixedEnd

