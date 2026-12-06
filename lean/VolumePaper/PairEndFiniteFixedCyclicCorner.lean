import VolumePaper.PairEndFixedGroupBox
import VolumePaper.PairEndFiveCoreCertificate
import VolumePaper.PairEndFiniteCyclic
import VolumePaper.PairEndFiniteFivePartition

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd VolumePaper.FixedEnd
open scoped BigOperators
noncomputable section

def coreBox (X : FiveBox) : FiveSpectral.Box := ⟨⟨X.base.b0,X.base.b1⟩,⟨X.base.h0,X.base.h1⟩,
  ⟨X.base.a0,X.base.a1⟩,⟨X.base.j0,X.base.j1⟩,⟨X.f0,X.f1⟩⟩

theorem coreUnit (i : ℤ) : (FiveSpectral.q i:ℝ)=realUnit i := by
  simp [FiveSpectral.q,realUnit,FiveSpectral.S,S]

theorem fixed_cyclic_real_corner {m : ℕ} (v : Fin (2+(m+1))→ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (total : ∑i : Fin (m+1),v (i.natAdd 2)=1)
    (X : FiveBox) (K : ℤ) (L : Fin 3→ℝ) (V : Square 3)
    (bpos : 0<realUnit X.base.b0) (hpos : 0<realUnit X.base.h1) (H1 : realUnit X.base.h1≤1)
    (Ap : 0≤realUnit X.base.a0) (Ab : realUnit X.base.a1≤realUnit X.base.b0)
    (Lp : ∀i,0≤L i) (vo : Orthogonal V)
    (test : ∀l : Fin 3,
      let M := V.submatrix l.succAbove Fin.castSucc
      let w := fun i=>V (l.succAbove i) (Fin.last 2)
      let Q := M⁻¹*(realUnit X.base.a0 • vecMulVec w w+diagonal (L ∘ l.succAbove))*M⁻¹ᵀ
      M.det≠0 ∧ realUnit K≤1+fixedCoreMerit (diagonal ![realUnit X.base.b0/realUnit X.base.h1,realUnit X.base.b0]) Q (realUnit X.base.a1))
    (bLo : realUnit X.base.b0≤v ((1:Fin 2).castAdd (m+1)))
    (hHi : v ((1:Fin 2).castAdd (m+1))/v ((0:Fin 2).castAdd (m+1))≤realUnit X.base.h1)
    (aLo : realUnit X.base.a0≤v ((0:Fin (m+1)).natAdd 2))
    (aHi : v ((0:Fin (m+1)).natAdd 2)≤realUnit X.base.a1)
    (caps : ∀i : Fin 3,L i≤∑j : Fin m,if j.val%3=i.val then v (j.succ.natAdd 2) else 0) :
    min (realUnit X.base.b0+(∑i : Fin (m+1),if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0)) (realUnit K)≤x v 2 := by
  let A := v ((0:Fin (m+1)).natAdd 2)
  let B := A
  have bound (j : Fin m) : v (j.succ.natAdd 2)≤B := order (by change 2+0≤2+(j.val+1);omega)
  let w := fun j : Fin m => v (j.succ.natAdd 2)
  have rest : A+∑j,w j=1 := by simpa only [Fin.sum_univ_succ] using total
  have ws : Antitone w := by
    intro i j h
    apply order
    change 2+(i.val+1)≤2+(j.val+1)
    exact Nat.add_le_add_left (Nat.succ_le_succ h) _
  obtain ⟨d,F,ft⟩ := sharp_cyclic_layout_tagged (N:=2+1) (by omega) B w (fun _ => (vp _).le) ws (vp _).le bound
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
  let b := realUnit X.base.b0
  let H := realUnit X.base.h1
  let a := b/H
  have ah : b≤a := (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left H1 bpos.le).trans_eq (mul_one _))
  have aa : a≤v ((0:Fin 2).castAdd (m+1)) :=
    (div_le_iff₀ hpos).mpr (bLo.trans (by simpa [mul_comm] using (div_le_iff₀ (vp _)).mp hHi))
  have head (i : Fin 2) : ![a,b] i≤v (i.castAdd (m+1)) := by fin_cases i <;> first | exact aa | exact bLo
  have base (i : Fin 2) : b≤v (i.castAdd (m+1)) := bLo.trans (order (by change i.val≤1;omega))
  have lift := fixed_group_box d f first v vp order A (realUnit X.base.a0) (realUnit X.base.a1) b reserve Ap aLo aHi bpos
    ![a,b] (by intro i;fin_cases i <;> first | exact div_pos bpos hpos | exact bpos) head base
    (by intro i;fin_cases i <;> first | exact Ab.trans ah | exact Ab)
    L Lp
    (fun i => (caps i).trans_eq (tagged i).symm) cap norm V vo
    (fun i=>(test i).1) (realUnit K) (fun i=>(test i).2)
  exact lift


theorem fixed_cyclic_corner {m : ℕ} (v : Fin (2+(m+1))→ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (total : ∑i : Fin (m+1),v (i.natAdd 2)=1)
    (X : FiveBox) (K : ℤ) (L : Fin 3→ℚ) (core : Matrix (Fin 3) (Fin 3) ℤ)
    (chk : FiveSpectral.coreCheckCorner (coreBox X) core L K=true)
    (bLo : realUnit X.base.b0≤v ((1:Fin 2).castAdd (m+1)))
    (hHi : v ((1:Fin 2).castAdd (m+1))/v ((0:Fin 2).castAdd (m+1))≤realUnit X.base.h1)
    (aLo : realUnit X.base.a0≤v ((0:Fin (m+1)).natAdd 2))
    (aHi : v ((0:Fin (m+1)).natAdd 2)≤realUnit X.base.a1)
    (caps : ∀i : Fin 3,(L i:ℝ)≤∑j : Fin m,if j.val%3=i.val then v (j.succ.natAdd 2) else 0) :
    min (realUnit X.base.b0+(∑i : Fin (m+1),if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0)) (realUnit K)≤x v 2 := by
  obtain ⟨_,_,_,bp',hp',h1',A0',Lp,ab',_⟩ := of_decide_eq_true chk
  have corner := FiveSpectral.coreCheck_corner (coreBox X) core L K chk
  dsimp only [coreBox] at corner
  simp only [coreUnit] at corner
  apply fixed_cyclic_real_corner v vp order total X K (fun i=>(L i:ℝ)) (normalizedIntegralCore core)
    _ _ _ _ _ _ corner.1 corner.2 bLo hHi aLo aHi caps
  all_goals try rw [←coreUnit,←coreUnit]
  all_goals try rw [←coreUnit]
  · exact_mod_cast bp'
  · exact_mod_cast hp'
  · exact_mod_cast h1'
  · exact_mod_cast A0'
  · exact_mod_cast ab'
  · intro i;change 0≤(L i:ℝ);exact_mod_cast Lp i
end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
