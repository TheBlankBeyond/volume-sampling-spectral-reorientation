import VolumePaper.PairEndFiveTemplateFastMatrix

namespace VolumePaper.PairEnd.FiveTemplateFast
open Finset
open scoped BigOperators

theorem sum5 (f : Fin 5→ℚ) : (∑i,f i)=f 0+f 1+f 2+f 3+f 4 := by
  simp [Fin.sum_univ_succ] <;> ring

def pairSum (f : Fin 5→Fin 5→ℚ) := f 0 1+f 0 2+f 0 3+f 0 4+f 1 2+f 1 3+f 1 4+f 2 3+f 2 4+f 3 4

theorem sum_symmetric (f : Fin 5→Fin 5→ℚ) (diag : ∀a,f a a=0) (sym : ∀a b,f a b=f b a) :
    (∑i,∑j,f i j)=2*pairSum f := by
  simp only [sum5,diag,sym 1 0,sym 2 0,sym 3 0,sym 4 0,sym 2 1,sym 3 1,sym 4 1,sym 3 2,sym 4 2,sym 4 3,pairSum]
  ring

theorem weight_diag (d : List (Fin 5→ℤ)) (i j a : Fin 5) : integerTemplateWeight d i j a a=0 := by
  simp [integerTemplateWeight]

theorem weights_swap_column (d : List (Fin 5→ℤ)) (i j a b : Fin 5) :
    integerTemplateWeight d i j a b=integerTemplateWeight d i j b a := by
  unfold integerTemplateWeight;ring

theorem weights_swap_rows (d : List (Fin 5→ℤ)) (i j : Fin 5) :
    weightRow d i j=weightRow d j i := by
  have E : integerTemplateWeight d i j=integerTemplateWeight d j i := by
    funext a b;unfold integerTemplateWeight;ring
  simp only [weightRow,E]

def levels (v : Five ℤ) (T : ℤ) (i : Fin 5) : ℚ := (v.get i:ℚ)/T

theorem total_eq (v : Five ℤ) (T : ℤ) : (∑i,levels v T i)=(total v:ℚ)/T := by
  rw [sum5]
  change (v.a:ℚ)/T+(v.b:ℚ)/T+(v.c:ℚ)/T+(v.d:ℚ)/T+(v.e:ℚ)/T=((v.a+v.b+v.c+v.d+v.e:ℤ):ℚ)/T
  push_cast;ring

theorem denominator_eq (d : List (Fin 5→ℤ)) (v : Five ℤ) (T : ℤ) (i j : Fin 5) :
    rationalTemplateDen d (levels v T) i j=2*(dot (weightRow d i j) (prodArg v):ℚ)/(T:ℚ)^2 := by
  unfold rationalTemplateDen
  rw [sum_symmetric]
  · simp only [pairSum,dot,weightRow,packed,prodArg,levels,Int.cast_add,Int.cast_mul];ring
  · intro a;simp only [weight_diag,Int.cast_zero,mul_zero]
  · intro a b;rw [weights_swap_column d i j a b];ring

theorem numerator_eq (d : List (Fin 5→ℤ)) (v : Five ℤ) (T : ℤ) (i j : Fin 5) :
    rationalTemplateNum d (levels v T) i j=2*(dot (weightRow d i j) (scoreArg v 0 1):ℚ)/(T:ℚ)^3 := by
  unfold rationalTemplateNum
  rw [total_eq,sum_symmetric]
  · simp only [pairSum,dot,weightRow,packed,scoreArg,levels,Int.cast_add,Int.cast_sub,
      Int.cast_mul,Int.cast_one,Int.cast_zero];ring
  · intro a;simp only [weight_diag,Int.cast_zero,mul_zero,zero_mul]
  · intro a b;rw [weights_swap_column d i j a b];ring

theorem score_eq (w : Ten ℤ) (v : Five ℤ) (l r : ℤ) :
    dot w (scoreArg v l r)=r*dot w (scoreArg v 0 1)-l*dot w (prodArg v) := by
  simp only [dot,scoreArg,prodArg,packed]
  ring

theorem ordered_mem {α : Type} (f : Fin 5→Fin 5→α) (i j : Fin 5) (h : i<j) :
    f i j∈pairList f := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim ((by decide : ¬ _) h) | simp [pairList]

end VolumePaper.PairEnd.FiveTemplateFast

