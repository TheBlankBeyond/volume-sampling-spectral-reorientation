import VolumePaper.PairEndFiveWeakLayout
import VolumePaper.PairEndDirectGroupMerits
import VolumePaper.PairEndFiveSpectralBox

namespace VolumePaper.PairEnd.FiveGroupedAnalytic
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The two explicit group merits at five rows share the cubic root and the
normalized terminal lower bound. The repeated-group loss is the actual last atom. -/
theorem physical_group_merits (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) :
    ∃(Y : Fin 3→ℝ) (z : ℝ), (∑i,Y i)=1+2*v 2 ∧
      (∀i,v 2≤Y i ∧ Y i≤min (min 1 (v 2+(1-v 2+2*v 3)/3)) (v 2+v 3)) ∧
      FiveWeak.starZ≤z ∧ z≤(1+2*v 2)/3 ∧
      z^2*(z+1+2*v 2)=4*(Y 0*Y 1*Y 2) ∧
      min (v 1+v 4) (1+symmetricMerit (v 1) (v 2) 0 (1+z))≤x v 2 ∧
      (1+z≤v 0+v 1-2*v 2 →
       min (v 1+v 4) (1+determinantMerit (v 1) (v 1/v 0) (v 2) 0 (1+z))≤x v 2) := by
  let tail (j : Fin 3) := v (j.natAdd 2)
  have mt : ∑j,tail j=1 := by rw [Fin.sum_univ_three];exact mass
  have ant : Antitone tail := fun _ _ h => ord (Nat.add_le_add_left h _)
  have oa : v 2≤v 1 := ord (by decide)
  have ob : v 1≤v 0 := ord (by decide)
  have oj : v 3≤v 2 := ord (by decide)
  have head (j : Fin 2) : v 1≤v (j.castAdd 3) := ord (by change j.val≤1;omega)
  have tb (j : Fin 2) : v (j.succ.natAdd 2)≤v 3 := ord (by change 3≤2+(j.val+1);omega)
  obtain ⟨Y,z,box,sum,_,zp,root,rng,tags,hx⟩ := cyclic_rotated_physical_comparisons_tagged
    (m:=2) v vp ord mt (v 1) (v 3) (vp _) head (vp _).le tb oj 0 le_rfl (le_max_left _ _)
  have yr i : 1/3≤Y i ∧ Y i≤1 := by simpa only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num] using box i
  have weight : (∑i,Y i)=1+2*v 2 := sum
  have top := (three_load_root Y (v 2) z yr (vp _).le zp weight root).2
  have cubic := three_load_cubic Y (v 2) z (fun i => by linarith only [(yr i).1]) zp weight root
  have shape : Y=cyclicTailLoads (m:=2) tail := funext tags
  have lower := actual_terminal_cyclic_root_lower tail ant (fun _ => (vp _).le) mt (vp _) z zp (shape ▸ root)
  have base : normalizedPrefix 2=FiveWeak.starZ := by norm_num [normalizedPrefix,occupancyRoot,FiveWeak.starZ];ring
  have values : Y=![v 2+v 3,v 2+v 4,v 2] := by
    rw [shape];funext i;fin_cases i <;> simp [cyclicTailLoads,tail,Fin.sum_univ_two]
  have last : (∑i : Fin 3,if 2 ≤ i.val then v (i.natAdd 2) else 0)=v 4 := by
    simp [Fin.sum_univ_three]
  have D : diagonal (fun j : Fin 2 => v (j.castAdd 3))=diagonal ![v 0,v 1] := by
    congr 1;funext j;fin_cases j <;> rfl
  refine ⟨Y,z,weight,?_,base ▸ lower,top,cubic,?_,?_⟩
  · intro i
    have rr := rng i
    change v 2+0≤Y i ∧ Y i≤v 2+(1-v 2+2*v 3)/3 at rr
    refine ⟨by linarith only [rr.1],le_min (le_min (yr i).2 rr.2) ?_⟩
    rw [values];fin_cases i <;> simp <;> linarith only [ord (show (3:Fin 5)≤4 by decide),vp 3]
  · rw [←last]
    apply hx
    intro Q tr fl _
    have c := symmetric_two_head_comparison Q (v 0) (v 1) (v 2) 0 (vp _) ob (vp _).le oa le_rfl fl
    dsimp only at c
    rw [D,←tr]
    change 1+symmetricMerit (v 1) (v 2) 0 Q.trace≤
      1+Q.trace-((diagonal ![v 0,v 1]+Q)⁻¹*(Q*Q+v 2 • Q)).trace
    dsimp only [symmetricMerit]
    linarith only [c]
  · intro guard
    rw [←last];apply hx
    intro Q tr fl rt
    rw [←tr] at guard rt
    have c := rotated_two_head_comparison Q (v 0) (v 1) (v 2) 0 (vp _) ob (vp _).le le_rfl fl guard rt
    dsimp only at c
    rw [D,←tr]
    change 1+determinantMerit (v 1) (v 1/v 0) (v 2) 0 Q.trace≤
      1+Q.trace-((diagonal ![v 0,v 1]+Q)⁻¹*(Q*Q+v 2 • Q)).trace
    linarith only [c]

end
end VolumePaper.PairEnd.FiveGroupedAnalytic
