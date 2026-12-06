import VolumePaper.PairEndDirectRotatedCyclic
import VolumePaper.PairEndDirectSymmetric
import VolumePaper.PairEndDirectDeterminant
import VolumePaper.PairEndDirectCubic

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

def symmetricMerit (b A g η : ℝ) := (b-A)*((η-g)/(b+(η-g))+g/(b+g))

/-- The real compact grouped comparison, simultaneously for every physical
two-row support and both original compact certificate merits. -/
theorem physical_compact_group_merits {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑j : Fin (m+1),v (j.natAdd 2))=1)
    (B g : ℝ) (bp : 0≤B) (tailBound : ∀j : Fin m,v (j.succ.natAdd 2)≤B)
    (BA : B≤v ((0 : Fin (m+1)).natAdd 2)) (gp : 0≤g)
    (gg : g≤max 0 ((1-v ((0 : Fin (m+1)).natAdd 2)-2*B)/3)) :
    let a := v ((0 : Fin 2).castAdd (m+1))
    let b := v ((1 : Fin 2).castAdd (m+1))
    let A := v ((0 : Fin (m+1)).natAdd 2)
    let missed := b+(∑i : Fin (m+1),if (2 : ℕ)≤(i : ℕ) then v (i.natAdd 2) else 0)
    ∃ (Y : Fin 3 → ℝ) (z : ℝ),
      (∑i,Y i)=1+2*A ∧ (∀i,A+g≤Y i ∧ Y i≤min 1 (A+(1-A+2*B)/3)) ∧
      1/3≤z ∧ z≤(1+2*A)/3 ∧ z^2*(z+1+2*A)=4*(Y 0*Y 1*Y 2) ∧
      min missed (1+symmetricMerit b A g (1+z))≤x v 2 ∧
      (1+z≤a+b-2*A → min missed (1+determinantMerit b (b/a) A g (1+z))≤x v 2) := by
  let a := v ((0 : Fin 2).castAdd (m+1))
  let b := v ((1 : Fin 2).castAdd (m+1))
  let A := v ((0 : Fin (m+1)).natAdd 2)
  have ab : b≤a := order (by change 0≤1;decide)
  have Ab : A≤b := order (by change 1≤2+0;decide)
  have bb : 0<b := vp _
  have Ap : 0<A := vp _
  have head (j : Fin 2) : b≤v (j.castAdd (m+1)) := order (by change j.val≤1;omega)
  obtain ⟨Y,z,raw,tot,spread,zp,root,box,all⟩ := cyclic_rotated_physical_comparisons v vp order mass b B
    bb head bp tailBound BA g gp gg
  have yh (j) : 1/3≤Y j ∧ Y j≤1 := by norm_num at *;exact raw j
  have Yp (i) : 0<Y i := by linarith only [(yh i).1]
  have caps := three_load_root Y A z yh Ap.le zp tot root
  have cubic := three_load_cubic Y A z Yp zp tot root
  have diag : diagonal (fun j : Fin 2 => v (j.castAdd (m+1)))=diagonal ![a,b] := by
    congr 1;funext i;fin_cases i <;> rfl
  refine ⟨Y,z,tot,fun i => ⟨(box i).1,le_min (yh i).2 (box i).2⟩,by linarith only [caps.1,Ap],
    caps.2,cubic,?_,?_⟩
  · apply all
    intro Q tr fl rt
    have cmp := symmetric_two_head_comparison Q a b A g bb ab Ap.le Ab gp fl
    dsimp only at cmp
    rw [diag,←tr]
    dsimp only [symmetricMerit]
    linarith only [cmp]
  · intro guard
    apply all
    intro Q tr fl rt
    rw [←tr] at rt guard
    have cmp := rotated_two_head_comparison Q a b A g bb ab Ap.le gp fl guard rt
    dsimp only at cmp
    rw [diag,←tr]
    linarith only [cmp]

end
end VolumePaper.PairEnd
