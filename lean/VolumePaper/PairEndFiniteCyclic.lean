import VolumePaper.PairEndDirectRotatedCyclic
import VolumePaper.PairEndTerminalOccupancyCounts

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

/-- A cyclic residue class contains at most the rounded bin capacity. -/
theorem finite_bin_capacity {m p : ℕ} (size : m≤3*p) (w : Fin m→ℝ) (B : ℝ)
    (Bp : 0≤B) (cap : ∀j,w j≤B) (i : Fin 3) :
    (∑j : Fin m,if j.val%3=i.val then w j else 0)≤p*B := by
  have step := sum_le_sum (s:=univ) (fun (j : Fin m) _ =>
    show (if j.val%3=i.val then w j else 0)≤(if j.val%3=i.val then B else 0) by
      split <;> first | exact cap _ | exact le_rfl)
  apply step.trans
  rw [Fin.sum_univ_eq_sum_range (fun j => if j%3=i.val then B else 0),←sum_filter,
    sum_const,nsmul_eq_mul,cyclic_count_eq]
  apply mul_le_mul_of_nonneg_right _ Bp
  exact_mod_cast (show (m+2-i.val)/3≤p by omega)

theorem finite_bin_ranges {m p : ℕ} (size : m≤3*p) (w : Fin m→ℝ)
    (wp : ∀j,0≤w j) (ord : Antitone w) (A B : ℝ) (Bp : 0≤B)
    (cap : ∀j,w j≤B) (mass : A+∑j,w j=1) :
    let T := fun i : Fin 3 => ∑j : Fin m,if j.val%3=i.val then w j else 0
    ∀i,max (max 0 ((1-A-2*B)/3)) (1-A-2*p*B)≤T i ∧
      T i≤min (p*B) ((1-A+2*B)/3) := by
  let T := fun i : Fin 3 => ∑j : Fin m,if j.val%3=i.val then w j else 0
  obtain ⟨d,f,H⟩ := sharp_cyclic_layout_tagged (N:=3) (by decide) B w wp ord Bp cap
  obtain ⟨total,spread,lower,tags⟩ := H
  simp_rw [tags] at total spread lower
  change ∑i,T i=∑j,w j at total
  change ∀i j,T i≤T j+B at spread
  change ∀i,(∑j,w j)-((3:ℝ)-1)*B≤3*T i at lower
  rw [Fin.sum_univ_three] at total
  have nonneg i : 0≤T i := sum_nonneg (fun j _ => by split <;> first | apply wp | exact le_rfl)
  have capped i : T i≤p*B := finite_bin_capacity size w B Bp cap i
  change ∀i,max (max 0 ((1-A-2*B)/3)) (1-A-2*p*B)≤T i ∧ T i≤min (p*B) ((1-A+2*B)/3)
  intro i
  refine ⟨max_le (max_le (nonneg i) (by linarith only [lower i,mass])) ?_,le_min (capped i) ?_⟩
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      nlinarith only [capped 0,capped 1,capped 2,total,mass]
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      linarith only [spread 0 1,spread 0 2,spread 1 0,spread 1 2,spread 2 0,spread 2 1,total,mass]

/-- The floor passed to the physical covariance is certified on the actual
    three bins, allowing finite-capacity and higher-order tail estimates. -/
theorem finite_cyclic_rotated_comparisons {m : ℕ}
    (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (total : (∑j : Fin (m+1),v (j.natAdd 2))=1) (b B : ℝ) (bp : 0<b)
    (head : ∀j : Fin 2,b≤v (j.castAdd (m+1))) (Bpos : 0≤B)
    (bound : ∀j : Fin m,v (j.succ.natAdd 2)≤B) (BA : B≤v ((0 : Fin (m+1)).natAdd 2))
    (g : ℝ) (gp : 0≤g) (gcap : ∀i : Fin 3,g≤∑j : Fin m,if j.val%3=i.val then v (j.succ.natAdd 2) else 0) :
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
  have floor i : g≤T i := (gcap i).trans_eq (tagged i).symm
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


end
end VolumePaper.PairEnd

