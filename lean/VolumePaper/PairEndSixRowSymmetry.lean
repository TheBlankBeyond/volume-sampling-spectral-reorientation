import VolumePaper.PairEndSixCanceled

namespace VolumePaper.PairEnd.SixExplicitCore
open Matrix
set_option linter.unusedSimpArgs false

def rowGroup (i : Fin 6) : Fin 3 := ⟨i.val%3,by omega⟩
def rowSign (i : Fin 6) : ℤ := if i.val<3 then 1 else -1

theorem row_group_first (a : Fin 3) : rowGroup (a.castAdd 3)=a := by
  apply Fin.ext
  change a.val%3=a.val
  omega

theorem row_group_second (a : Fin 3) : rowGroup (a.natAdd 3)=a := by
  apply Fin.ext
  change (3+a.val)%3=a.val
  omega

theorem six_first (T : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 6) (a : Fin 3) :
    sixMatrix T i (a.castAdd 3)=T (rowGroup i) a := by
  obtain ⟨u,rfl⟩ := (@finSumFinEquiv 3 3).surjective i
  cases u with
  | inl j =>
    change sixMatrix T (j.castAdd 3) (a.castAdd 3)=_
    change fromBlocks T (1:Matrix (Fin 3) (Fin 3) ℤ) T (-1)
      (finSumFinEquiv.symm (j.castAdd 3)) (finSumFinEquiv.symm (a.castAdd 3))=
      T (rowGroup (j.castAdd 3)) a
    rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castAdd,row_group_first]
    rfl
  | inr j =>
    change sixMatrix T (j.natAdd 3) (a.castAdd 3)=_
    change fromBlocks T (1:Matrix (Fin 3) (Fin 3) ℤ) T (-1)
      (finSumFinEquiv.symm (j.natAdd 3)) (finSumFinEquiv.symm (a.castAdd 3))=
      T (rowGroup (j.natAdd 3)) a
    rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,row_group_second]
    rfl

theorem six_second (T : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 6) (a : Fin 3) :
    sixMatrix T i (a.natAdd 3)=if rowGroup i=a then rowSign i else 0 := by
  obtain ⟨u,rfl⟩ := (@finSumFinEquiv 3 3).surjective i
  cases u with
  | inl j =>
    change sixMatrix T (j.castAdd 3) (a.natAdd 3)=_
    have lt : (j.castAdd 3).val<3 := j.isLt
    change fromBlocks T (1:Matrix (Fin 3) (Fin 3) ℤ) T (-1)
      (finSumFinEquiv.symm (j.castAdd 3)) (finSumFinEquiv.symm (a.natAdd 3))=
      (if rowGroup (j.castAdd 3)=a then rowSign (j.castAdd 3) else 0)
    rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,row_group_first]
    rw [fromBlocks_apply₁₂,rowSign,if_pos lt,Matrix.one_apply]
  | inr j =>
    change sixMatrix T (j.natAdd 3) (a.natAdd 3)=_
    have le : ¬(j.natAdd 3).val<3 := by change ¬3+j.val<3; omega
    change fromBlocks T (1:Matrix (Fin 3) (Fin 3) ℤ) T (-1)
      (finSumFinEquiv.symm (j.natAdd 3)) (finSumFinEquiv.symm (a.natAdd 3))=
      (if rowGroup (j.natAdd 3)=a then rowSign (j.natAdd 3) else 0)
    rw [finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_natAdd,row_group_second]
    rw [fromBlocks_apply₂₂,rowSign,if_neg le,Matrix.neg_apply,Matrix.one_apply]
    by_cases h : j=a <;> simp [h,eq_comm]

def sixMinor (Z : Matrix (Fin 6) (Fin 6) ℤ) (i j a b : Fin 6) : ℤ :=
  Z i a*Z j b-Z i b*Z j a

theorem six_minor_swap_rows (Z : Matrix (Fin 6) (Fin 6) ℤ) (i j a b : Fin 6) :
    (sixMinor Z i j a b)^2=(sixMinor Z j i a b)^2 := by unfold sixMinor;ring

theorem six_minor_different_groups (T : Matrix (Fin 3) (Fin 3) ℤ) (i j a b : Fin 6)
    (dif : rowGroup i≠rowGroup j) :
    (sixMinor (sixMatrix T) i j a b)^2 =
      (sixMinor (sixMatrix T) ((rowGroup i).castAdd 3) ((rowGroup j).castAdd 3) a b)^2 := by
  have si : (rowSign i)^2=1 := by unfold rowSign; split <;> norm_num
  have sj : (rowSign j)^2=1 := by unfold rowSign; split <;> norm_num
  have sc (g : Fin 3) : rowSign (g.castAdd 3)=1 := by
    unfold rowSign
    exact if_pos g.isLt
  let F := @finSumFinEquiv 3 3
  obtain ⟨a,rfl⟩ := F.surjective a
  obtain ⟨b,rfl⟩ := F.surjective b
  rcases a with a|a <;> rcases b with b|b
  · change (sixMinor _ i j (a.castAdd 3) (b.castAdd 3))^2=_
    simp only [sixMinor,F,finSumFinEquiv_apply_left,six_first,row_group_first]
  · change (sixMinor _ i j (a.castAdd 3) (b.natAdd 3))^2=_
    by_cases ua : rowGroup i=b <;> by_cases va : rowGroup j=b
    · exact (dif (ua.trans va.symm)).elim
    · simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_first,six_second,
        row_group_first,ua,va,if_true,if_false,sc,mul_zero,zero_sub,mul_one,one_mul,neg_sq,mul_pow,si]
    · simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_first,six_second,
        row_group_first,ua,va,if_true,if_false,sc,mul_zero,zero_mul,sub_zero,mul_one,mul_pow,sj]
    · simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_first,six_second,
        row_group_first,ua,va,if_false,zero_mul,mul_zero,sub_zero]
  · change (sixMinor _ i j (a.natAdd 3) (b.castAdd 3))^2=_
    by_cases ua : rowGroup i=a <;> by_cases va : rowGroup j=a
    · exact (dif (ua.trans va.symm)).elim
    · simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_first,six_second,
        row_group_first,ua,va,if_true,if_false,sc,mul_zero,sub_zero,one_mul,mul_pow,si]
    · simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_first,six_second,
        row_group_first,ua,va,if_true,if_false,sc,zero_mul,zero_sub,mul_one,neg_sq,mul_pow,sj]
    · simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_first,six_second,
        row_group_first,ua,va,if_false,zero_mul,mul_zero,sub_zero]
  · change (sixMinor _ i j (a.natAdd 3) (b.natAdd 3))^2=_
    by_cases ab : a=b
    · subst b
      simp only [F,finSumFinEquiv_apply_right,sixMinor,sub_self]
    by_cases ua : rowGroup i=a <;> by_cases va : rowGroup j=a <;>
      by_cases ub : rowGroup i=b <;> by_cases vb : rowGroup j=b
    all_goals first
      | exact (dif (ua.trans va.symm)).elim
      | exact (dif (ub.trans vb.symm)).elim
      | simp only [sixMinor,F,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,six_second,
          row_group_first,ua,va,ub,vb,ab,Ne.symm ab,sc,if_true,if_false,mul_zero,zero_mul,zero_sub,sub_zero,
          mul_one,one_mul,neg_sq,mul_pow,one_pow,si,sj]

theorem six_minor_same_group (T : Matrix (Fin 3) (Fin 3) ℤ) (i j a b : Fin 6)
    (dif : i≠j) (same : rowGroup i=rowGroup j) :
    (sixMinor (sixMatrix T) i j a b)^2 =
      (sixMinor (sixMatrix T) ((rowGroup i).castAdd 3) ((rowGroup i).natAdd 3) a b)^2 := by
  let f : Fin 6 := (rowGroup i).castAdd 3
  let s : Fin 6 := (rowGroup i).natAdd 3
  have h (z : Fin 6) (G : rowGroup z=rowGroup i) : z=f ∨ z=s := by
    have n := congrArg Fin.val G
    change z.val%3=i.val%3 at n
    have cut : z.val=i.val%3 ∨ z.val=3+i.val%3 := by omega
    exact cut.imp Fin.ext Fin.ext
  rcases h i rfl with R|R <;> rcases h j same.symm with S|S
  · exact (dif (R.trans S.symm)).elim
  · rw [R,S]
    have gf : rowGroup f=rowGroup i := row_group_first _
    rw [gf]
  · rw [R,S,show rowGroup s=rowGroup i from row_group_second _]
    exact six_minor_swap_rows _ _ _ _ _
  · exact (dif (R.trans S.symm)).elim

#print axioms six_minor_different_groups
#print axioms six_minor_same_group
end VolumePaper.PairEnd.SixExplicitCore
