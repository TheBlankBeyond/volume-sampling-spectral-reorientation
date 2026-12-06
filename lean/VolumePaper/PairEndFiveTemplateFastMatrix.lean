import VolumePaper.PairEndFiveTemplateFastRaw
import VolumePaper.PairEndRationalTemplate

namespace VolumePaper.PairEnd.FiveTemplateFast
open Matrix Finset
open scoped BigOperators

theorem get_ofFun {α : Type} (f : Fin 5→α) : (Five.ofFun f).get=f := by
  funext i;fin_cases i <;> rfl

def mat (M : Five (Five ℤ)) : Matrix (Fin 5) (Fin 5) ℤ := fun i j => (M.get i).get j

theorem dot5_eq (u v : Five ℤ) : dot5 u v=∑i,u.get i*v.get i := by
  simp [dot5,Five.get,Fin.sum_univ_succ] <;> ring

theorem matrix_update_get (M : Five (Five ℤ)) (w : Five ℤ) (i j : Fin 5) :
    mat (matrixUpdate M w) i j=dot5 w w*mat M i j-2*dot5 (M.get i) w*w.get j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem matrix_update (M : Five (Five ℤ)) (w : Five ℤ) :
    mat (matrixUpdate M w)=mat M*integerReflection w.get := by
  ext i j
  rw [matrix_update_get,dot5_eq,dot5_eq]
  simp only [integerReflection,reflectionScale,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_vecMulVec,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    Matrix.mulVec,dotProduct]
  change _=_*mat M i j-2*((∑k,(M.get i).get k*w.get k)*w.get j)
  ring

theorem identity_mat : mat identity=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem raw_fold (ds : List (Five ℤ)) (M : Five (Five ℤ)) :
    mat (ds.foldl matrixUpdate M)=mat M*integerReflectionProduct (ds.map Five.get) := by
  induction ds generalizing M with
  | nil => simp [integerReflectionProduct]
  | cons w t ih =>
    simp only [List.foldl_cons,List.map_cons,integerReflectionProduct,List.prod_cons]
    rw [ih,matrix_update,Matrix.mul_assoc]
    rfl

theorem raw_product (ds : List (Five ℤ)) :
    mat (rawProduct ds)=integerReflectionProduct (ds.map Five.get) := by
  rw [rawProduct,raw_fold,identity_mat,Matrix.one_mul]

def weightRow (d : List (Fin 5→ℤ)) (i j : Fin 5) := packed (integerTemplateWeight d i j)

theorem weight_rows (d : List (Five ℤ)) :
    weightRows (rawProduct d)=pairList (weightRow (d.map Five.get)) := by
  change pairList (fun i j => packed fun a b =>
    (mat (rawProduct d) i a*mat (rawProduct d) j b-mat (rawProduct d) i b*mat (rawProduct d) j a)^2)=_
  rw [raw_product]
  rfl

theorem valid_iff (d : List (Five ℤ)) (ok : valid d=true) :
    (d.map Five.get).all (fun w => decide (∃i,w i≠0))=true := by
  refine List.all_eq_true.mpr ?_
  intro f hf
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp hf
  have nz := of_decide_eq_true ((List.all_eq_true.mp ok) w m)
  apply decide_eq_true
  rcases nz with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

end VolumePaper.PairEnd.FiveTemplateFast

