import VolumePaper.PairEndDirectRotatedProtector
import VolumePaper.PairEndDirectCyclic
import VolumePaper.FixedEndActualPacks

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

/-- Every positive ordered spectrum admits the cyclic construction. The
leading 2 entries are arbitrary. The atom following the heads is retained
as the group axis, all other atoms are apportioned once. -/
theorem cyclic_rotated_physical_comparisons_tagged {m : ℕ}
    (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (total : (∑j : Fin (m+1),v (j.natAdd 2))=1) (b B : ℝ) (bp : 0<b)
    (head : ∀j : Fin 2,b≤v (j.castAdd (m+1))) (Bpos : 0≤B)
    (bound : ∀j : Fin m,v (j.succ.natAdd 2)≤B) (BA : B≤v ((0 : Fin (m+1)).natAdd 2))
    (g : ℝ) (gp : 0≤g) (gcap : g≤max 0 ((1-v ((0 : Fin (m+1)).natAdd 2)-2*B)/3)) :
    let A := v ((0 : Fin (m+1)).natAdd 2)
    ∃ (Y : Fin (2+1) → ℝ) (z : ℝ),
      (∀i,1/((2:ℝ)+1)≤Y i ∧ Y i≤1) ∧ (∑i,Y i)=1+(2:ℝ)*A ∧
      (∀i j,Y i≤Y j+B) ∧ 0<z ∧ (∑i,Y i/(z+2*Y i))=1 ∧
      (∀i,A+g≤Y i ∧ Y i≤A+(1-A+2*B)/3) ∧
      (∀i,Y i=A+∑j : Fin m,if j.val%3=i.val then v (j.succ.natAdd 2) else 0) ∧
      ∀L : ℝ,(∀Q : Square 2,Q.trace=1+z → (Q-g • 1).PosSemidef → Q 1 1≤3*(1+z)/4-g/2 →
        L≤1+Q.trace-((diagonal (fun j : Fin 2 => v (j.castAdd (m+1)))+Q)⁻¹*(Q*Q+A • Q)).trace) →
      min (b+(∑i : Fin (m+1),if 2 ≤ i.val then v (i.natAdd 2) else 0)) L≤x v 2 := by
  let A := v ((0 : Fin (m+1)).natAdd 2)
  change B≤A at BA
  let w := fun j : Fin m => v (j.succ.natAdd 2)
  have rest : A+∑j,w j=1 := by simpa only [Fin.sum_univ_succ] using total
  have ws : Antitone w := by
    intro i j h
    apply order
    change 2+(i.val+1)≤2+(j.val+1)
    exact Nat.add_le_add_left (Nat.succ_le_succ h) _
  obtain ⟨d,F,ft⟩ := sharp_cyclic_layout_tagged (N:=2+1) (by omega) B w (fun _ => (vp _).le) ws Bpos bound
  let f : (Fin (2+1) ⊕ (Σ i,Fin (d i))) ≃ Fin (2+(m+1)) :=
    ((Equiv.sumCongr (Equiv.refl _) F).trans finSumFinEquiv).trans (finCongr (by omega))
  have first (j : Fin 2) : f (.inl j.castSucc)=j.castAdd (m+1) := Fin.ext rfl
  have reserve : v (f (.inl (Fin.last 2)))=A := by rfl
  have post (i j) : v (f (.inr ⟨i,j⟩))=w (F ⟨i,j⟩) := by
    congr 1; apply Fin.ext
    simp [f,w,Fin.val_natAdd]; omega
  let T (i : Fin (2+1)) := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
  let Y (i : Fin (2+1)) := A+T i
  have loads (i) : T i=∑j : Fin (d i),w (F ⟨i,j⟩) := sum_congr rfl (fun j _ => post i j)
  obtain ⟨mass,spread,low,tagged⟩ := ft
  simp only [←loads] at mass spread low tagged
  have totalT : A+∑i,T i=1 := by rw [mass]; exact rest
  have ts i : 0≤T i := sum_nonneg (fun j _ => (vp _).le)
  have den : 0<(2:ℝ)+1 := by positivity
  have floor i : g≤T i := by
    apply gcap.trans
    apply max_le (ts i)
    change (1-A-2*B)/3≤T i
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    have L := low i
    push_cast at L
    linarith only [L,rest]
  let hd := (Fin.castAddEmb (m+1) : Fin 2 ↪ Fin (2+(m+1)))
  have mem (j : Fin (2+(m+1))) : j∈matchedPositions hd ↔ j.val<2 := mem_initial_heads _ _
  have cap j (h : j∉matchedPositions hd) : v j≤A := by
    apply order
    change 2+0≤j.val
    exact le_of_not_gt (fun d => h ((mem j).2 d))
  have norm : (∑j,if j∈matchedPositions hd then 0 else v j)=1 := by
    simp_rw [mem]
    rw [Fin.sum_univ_add]
    simpa [Fin.val_castAdd,Fin.val_natAdd,show ∀i : Fin (m+1),¬2+i.val≤1 by intro i;omega] using total
  obtain ⟨z,zp,root,lower⟩ := grouped_rotated_physical_comparisons d f first v vp order A b g reserve bp
    gp head cap norm totalT floor
  refine ⟨Y,z,?_,?_,?_,zp,root,?_,?_,lower⟩
  · intro i
    have L := low i
    push_cast at L
    have hT : T i≤∑j,T j := single_le_sum (s:=univ) (fun j _ => ts j) (mem_univ i)
    change 1/((2:ℝ)+1)≤A+T i ∧ A+T i≤1
    refine ⟨(div_le_iff₀ den).mpr ?_,by linarith only [hT,totalT]⟩
    linarith only [L,rest,BA]
  · change (∑i,Y i)=1+2*A
    simp only [Y,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num at *
    linarith only [totalT]
  · intro i j
    dsimp only [Y]
    linarith only [spread i j]
  · intro i
    change A+g≤A+T i ∧ A+T i≤A+(1-A+2*B)/3
    refine ⟨add_le_add_right (floor i) A,?_⟩
    have iSel : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    rw [Fin.sum_univ_three] at totalT
    rcases iSel with rfl|rfl|rfl <;> linarith only [totalT,spread 0 1,spread 0 2,
      spread 1 0,spread 1 2,spread 2 0,spread 2 1]
  · intro i
    exact congrArg (A+·) (tagged i)

theorem cyclic_rotated_physical_comparisons {m : ℕ}
    (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (total : (∑j : Fin (m+1),v (j.natAdd 2))=1) (b B : ℝ) (bp : 0<b)
    (head : ∀j : Fin 2,b≤v (j.castAdd (m+1))) (Bpos : 0≤B)
    (bound : ∀j : Fin m,v (j.succ.natAdd 2)≤B) (BA : B≤v ((0 : Fin (m+1)).natAdd 2))
    (g : ℝ) (gp : 0≤g) (gcap : g≤max 0 ((1-v ((0 : Fin (m+1)).natAdd 2)-2*B)/3)) :
    let A := v ((0 : Fin (m+1)).natAdd 2)
    ∃ (Y : Fin (2+1) → ℝ) (z : ℝ),
      (∀i,1/((2:ℝ)+1)≤Y i ∧ Y i≤1) ∧ (∑i,Y i)=1+(2:ℝ)*A ∧
      (∀i j,Y i≤Y j+B) ∧ 0<z ∧ (∑i,Y i/(z+2*Y i))=1 ∧
      (∀i,A+g≤Y i ∧ Y i≤A+(1-A+2*B)/3) ∧
      ∀L : ℝ,(∀Q : Square 2,Q.trace=1+z → (Q-g • 1).PosSemidef → Q 1 1≤3*(1+z)/4-g/2 →
        L≤1+Q.trace-((diagonal (fun j : Fin 2 => v (j.castAdd (m+1)))+Q)⁻¹*(Q*Q+A • Q)).trace) →
      min (b+(∑i : Fin (m+1),if 2 ≤ i.val then v (i.natAdd 2) else 0)) L≤x v 2 := by
  obtain ⟨Y,z,hY,hy,hs,hz,hroot,hload,_,hx⟩ :=
    cyclic_rotated_physical_comparisons_tagged v vp order total b B bp head Bpos bound BA g gp gcap
  exact ⟨Y,z,hY,hy,hs,hz,hroot,hload,hx⟩

end
end VolumePaper.PairEnd


