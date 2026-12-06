import VolumePaper.PairEndSixIntegerReplay

namespace VolumePaper.PairEnd.SixExplicitCore
open Finset Matrix VolumePaper.Model
open scoped BigOperators

/-- A nonzero coefficient of the upper triangle for one row pair. -/
structure SixMinorTerm where
  a : Fin 6
  b : Fin 6
  w : ℤ
  deriving DecidableEq

structure SixWeightRow where
  scale : ℤ
  terms : List SixMinorTerm

def sixCacheWeight (Z : Matrix (Fin 6) (Fin 6) ℤ) (i j a b : Fin 6) : ℤ :=
  (Z i a*Z j b-Z i b*Z j a)^2 * ∏l∈univ.erase a |>.erase b,columnSquareNorm Z l

def sixSparseCoefficient (xs : List SixMinorTerm) (a b : Fin 6) : ℤ :=
  (xs.map fun e=>if a=e.a ∧ b=e.b then e.w else 0).sum

def SixWeightRow.Valid (R : SixWeightRow) (T : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 6) : Prop :=
  0<R.scale ∧ (R.terms.all (fun e=>decide (e.a<e.b)))=true ∧
    ∀ a b : Fin 6,a<b → sixCacheWeight (sixMatrix T) i j a b=R.scale*sixSparseCoefficient R.terms a b

instance (R T i j) : Decidable (SixWeightRow.Valid R T i j) := by unfold SixWeightRow.Valid;infer_instance

def sixCacheCorner (B : FiveSpectral.Box) (i j : Fin 6) (z : Fin 6) : ℤ :=
  let H := B.h.hi
  let S := FiveSpectral.S
  if i.val%3=j.val%3 ∧ z.val=3+i.val%3 then S*H else
    ![B.b.lo*S,B.b.lo*H,B.a.lo*H,B.j.lo*H,B.f.lo*H,max 0 (S-B.a.hi-B.j.hi-B.f.hi)*H] z

def sixCacheDot (xs : List SixMinorTerm) (u : Fin 6→Fin 6→ℤ) : ℤ :=
  (xs.map fun e=>e.w*u e.a e.b).sum

private theorem sixSparse_dot (xs : List SixMinorTerm)
    (tri : xs.all (fun e=>decide (e.a<e.b))=true) (u : Fin 6→Fin 6→ℤ) :
    (∑a,∑b∈univ.filter (a<·),sixSparseCoefficient xs a b*u a b)=sixCacheDot xs u := by
  induction xs with
  | nil => simp [sixSparseCoefficient,sixCacheDot]
  | cons t xs ih =>
    have ab : t.a<t.b := of_decide_eq_true (Bool.and_eq_true_iff.mp tri).1
    have rest := ih (Bool.and_eq_true_iff.mp tri).2
    have one : (∑a : Fin 6,∑b ∈ univ.filter (a<·), (if a=t.a ∧ b=t.b then t.w else 0)*u a b)=t.w*u t.a t.b := by
      simp +contextual [ite_and,ite_mul,Finset.sum_ite_irrel,ab]
    simp only [sixSparseCoefficient,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    rw [one]
    change _+(∑a,∑b∈univ.filter (a<·),sixSparseCoefficient xs a b*u a b)=_
    rw [rest]
    rfl

private theorem sixScaled_dot (R : SixWeightRow) (T : Matrix (Fin 3) (Fin 3) ℤ)
    (i j : Fin 6) (ok : R.Valid T i j) (u : Fin 6→Fin 6→ℤ) :
    (∑a,∑b∈univ.filter (a<·),sixCacheWeight (sixMatrix T) i j a b*u a b)=R.scale*sixCacheDot R.terms u := by
  rw [←sixSparse_dot R.terms ok.2.1,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [ok.2.2 a b (mem_filter.mp hb).2,mul_assoc]

/-- The sparse row uses its prechecked integer weights and six explicit
corner entries. No determinants or column norms are evaluated at a leaf. -/
def sixCachedAt (B : FiveSpectral.Box) (R : SixWeightRow) (K : ℤ) (i j : Fin 6) : Bool :=
  let x := sixCacheCorner B i j
  let t := x 0+x 1+x 2+x 3+x 4+x 5-K*B.h.hi
  decide (0<sixCacheDot R.terms (fun a b=>x a*x b) ∧
    0≤sixCacheDot R.terms (fun a b=>x a*x b*(t-x a-x b)))

theorem sixCachedAt_sound (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (R : SixWeightRow)
    (K : ℤ) (i j : Fin 6) (ok : R.Valid T i j) (sign : sixCachedAt B R K i j=true) :
    integerSignsAt B T K i j := by
  let x := sixCacheCorner B i j
  let t := x 0+x 1+x 2+x 3+x 4+x 5-K*B.h.hi
  have tot : (∑z,x z)=x 0+x 1+x 2+x 3+x 4+x 5 := by simp [Fin.sum_univ_succ];ring
  obtain ⟨lo,hi⟩ := of_decide_eq_true sign
  let W := sixCacheWeight (sixMatrix T) i j
  change 0 < ∑a,∑b∈univ.filter (a<·),x a*x b*W a b ∧
    0 ≤ ∑a,∑b∈univ.filter (a<·),x a*x b*W a b*((∑z,x z)-x a-x b-K*B.h.hi)
  have den := sixScaled_dot R T i j ok (fun a b=>x a*x b)
  have num := sixScaled_dot R T i j ok (fun a b=>x a*x b*(t-x a-x b))
  have d := (mul_pos ok.1 lo)
  have n := mul_nonneg ok.1.le hi
  rw [←den] at d
  rw [←num] at n
  constructor
  · simpa only [W,mul_comm (x _*x _)] using d
  · refine n.trans_eq ?_
    apply sum_congr rfl;intro a _
    apply sum_congr rfl;intro b _
    rw [tot];dsimp only [W,t];ring

def sixCachePair : Fin 6→Fin 6×Fin 6 := ![(0,3),(1,4),(2,5),(0,1),(0,2),(1,2)]

def SixWeightCacheValid (C : Fin 6→SixWeightRow) (T : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀p : Fin 6,(C p).Valid T (sixCachePair p).1 (sixCachePair p).2

instance (C T) : Decidable (SixWeightCacheValid C T) := by unfold SixWeightCacheValid;infer_instance

def sixCachedSigns (B : FiveSpectral.Box) (C : Fin 6→SixWeightRow) (K : ℤ) : Bool :=
  let row (p : Fin 6) := sixCachedAt B (C p) K (sixCachePair p).1 (sixCachePair p).2
  row 0 && row 1 && row 2 && row 3 && row 4 && row 5

theorem sixCachedSigns_sound (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ)
    (C : Fin 6→SixWeightRow) (K : ℤ) (valid : SixWeightCacheValid C T)
    (checked : sixCachedSigns B C K=true) : integerSixSigns B T K := by
  have all (p : Fin 6) : integerSignsAt B T K (sixCachePair p).1 (sixCachePair p).2 := by
    apply sixCachedAt_sound B T (C p) K _ _ (valid p)
    unfold sixCachedSigns at checked
    simp only [Bool.and_eq_true] at checked
    fin_cases p <;> tauto
  constructor
  · intro g;fin_cases g
    · exact all 0
    · exact all 1
    · exact all 2
  · intro g h gh
    fin_cases g <;> fin_cases h
    all_goals try (exfalso;revert gh;decide)
    · exact all 3
    · exact all 4
    · exact all 5

#print axioms sixCachedSigns_sound
end VolumePaper.PairEnd.SixExplicitCore
