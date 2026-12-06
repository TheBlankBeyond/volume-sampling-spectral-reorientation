import VolumePaper.PairEndFiveWeakState
import VolumePaper.PairEndFiveWeakPhysical
import VolumePaper.PairEndDirectCyclic
import VolumePaper.PairEndDirectRotatedCyclic

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

theorem make_state (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) :
    ∃p : State,p.A=v 2 ∧ p.B=v 3 ∧ p.F=v 4 := by
  let a := v 2
  let b := v 3
  let f := v 4
  let T : Fin 3→ℝ := ![b,f,0]
  let Y (i : Fin 3) := a+T i
  have Fa : f≤b := ord (by decide)
  have Ba : b≤a := ord (by decide)
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have fp : 0<f := vp _
  have norm : a+b+f=1 := mass
  have Yp i : 0<Y i := by fin_cases i <;> simp [Y,T] <;> linarith
  have box i : 1/3≤Y i ∧ Y i≤1 := by fin_cases i <;> simp [Y,T] <;> constructor <;> linarith
  have yt : (∑i,Y i)=1+2*a := by simp [Y,T,Fin.sum_univ_three];linarith
  obtain ⟨z,zp,root,s,sp,s1,eqs⟩ := equalizing_group_loads (m:=3) (by decide) Y Yp
  let tail (j : Fin 3) := v (j.natAdd 2)
  have yo : Y=cyclicTailLoads (m:=2) tail := by
    funext i;fin_cases i <;> simp [Y,a,T,b,f,cyclicTailLoads,Fin.sum_univ_two,tail] <;> rfl
  have ant : Antitone tail := fun _ _ h => ord (Nat.add_le_add_left h _)
  have mt : ∑j,tail j=1 := by rw [Fin.sum_univ_three];exact mass
  have bottom := actual_terminal_cyclic_root_lower (m:=2) tail ant (fun _ => (vp _).le) mt ap z zp (yo ▸ root)
  have value : normalizedPrefix 2=starZ := by norm_num [normalizedPrefix,occupancyRoot,starZ];ring
  have upper := (three_load_root Y a z box ap.le zp yt root).2
  exact ⟨⟨a,b,f,z,s,ap,bp,fp,⟨Fa,Ba⟩,norm,zp,value ▸ bottom,upper,root,sp,s1,eqs⟩,rfl,rfl,rfl⟩

theorem five_partition (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) :
    ∃ (d : Fin 3→ℕ) (f : (Fin 3 ⊕ (Σ i,Fin (d i)))≃ Fin 5),
      (∀j : Fin 2, f (.inl j.castSucc)=j.castAdd 3) ∧
      v (f (.inl (Fin.last 2)))=v 2 ∧
      ∀i,(∑j : Fin (d i),v (f (.inr ⟨i,j⟩)))=(![v 3,v 4,0]:Fin 3→ℝ) i := by
  let w (j : Fin 2) := v (j.succ.natAdd 2)
  have h : Antitone w := fun i j hij => ord (by change 2+(i.val+1)≤2+(j.val+1);omega)
  obtain ⟨d,F,_,_,_,tags⟩ := sharp_cyclic_layout_tagged (N:=3) (by omega) (v 2) w
    (fun _ => (vp _).le) h (vp _).le (fun _ => ord (by change 2≤2+(_+1);omega))
  let f : (Fin 3 ⊕ (Σ i,Fin (d i)))≃Fin 5 := (Equiv.sumCongr (Equiv.refl _) F).trans finSumFinEquiv
  refine ⟨d,f,fun _ => Fin.ext rfl,rfl,?_⟩
  have post i j : v (f (.inr ⟨i,j⟩))=w (F ⟨i,j⟩) := by
    congr 1;apply Fin.ext;change 3+(F ⟨i,j⟩).val=2+((F ⟨i,j⟩).val+1);omega
  intro i
  simp only [post,tags]
  fin_cases i <;> simp [Fin.sum_univ_two,w] <;> rfl

end
end VolumePaper.PairEnd.FiveWeak
