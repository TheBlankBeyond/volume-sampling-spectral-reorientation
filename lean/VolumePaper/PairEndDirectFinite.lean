import VolumePaper.PairEndDirectProtector
import VolumePaper.PairEndDirectCyclic
import VolumePaper.FixedEndActualPacks

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

/-- Every positive ordered spectrum admits the cyclic construction. The
leading r entries are arbitrary. The atom following the heads is retained
as the group axis, all other atoms are apportioned once. -/
theorem cyclic_direct_physical_floor_tagged {r m : ℕ} (hr : 2<r+1)
    (v : Fin (r+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (total : (∑j : Fin (m+1),v (j.natAdd r))=1) (b B : ℝ) (bp : 0<b)
    (head : ∀j : Fin r,b≤v (j.castAdd (m+1))) (Bpos : 0≤B)
    (bound : ∀j : Fin m,v (j.succ.natAdd r)≤B) (BA : B≤v ((0 : Fin (m+1)).natAdd r)) :
    let A := v ((0 : Fin (m+1)).natAdd r)
    let g := max 0 ((1-A-(r:ℝ)*B)/((r:ℝ)+1))
    ∃ (Y : Fin (r+1) → ℝ) (z : ℝ),
      (∀i,1/((r:ℝ)+1)≤Y i ∧ Y i≤1) ∧ (∑i,Y i)=1+(r:ℝ)*A ∧
      (∀i j,Y i≤Y j+B) ∧ 0<z ∧ (∑i,Y i/(z+2*Y i))=1 ∧
      (min (b+(∑i : Fin (m+1),if r ≤ i.val then v (i.natAdd r) else 0))
        (1+(1+z)-(((1+z)-((r:ℝ)-1)*g)^2+((r:ℝ)-1)*g^2+A*(1+z))/b)≤x v r) ∧
      ∀i,Y i=A+∑j : Fin m,if j.val%(r+1)=i.val then v (j.succ.natAdd r) else 0 := by
  let A := v ((0 : Fin (m+1)).natAdd r)
  let g := max 0 ((1-A-(r:ℝ)*B)/((r:ℝ)+1))
  let w := fun j : Fin m => v (j.succ.natAdd r)
  have rest : A+∑j,w j=1 := by simpa only [Fin.sum_univ_succ] using total
  have ws : Antitone w := by
    intro i j h
    apply order
    change r+(i.val+1)≤r+(j.val+1)
    exact Nat.add_le_add_left (Nat.succ_le_succ h) _
  obtain ⟨d,F,ft⟩ := sharp_cyclic_layout_tagged (N:=r+1) (by omega) B w (fun _ => (vp _).le) ws Bpos bound
  let f : (Fin (r+1) ⊕ (Σ i,Fin (d i))) ≃ Fin (r+(m+1)) :=
    ((Equiv.sumCongr (Equiv.refl _) F).trans finSumFinEquiv).trans (finCongr (by omega))
  have first (j : Fin r) : f (.inl j.castSucc)=j.castAdd (m+1) := Fin.ext rfl
  have reserve : v (f (.inl (Fin.last r)))=A := by rfl
  have post (i j) : v (f (.inr ⟨i,j⟩))=w (F ⟨i,j⟩) := by
    congr 1; apply Fin.ext
    simp [f,w,Fin.val_natAdd]; omega
  let T (i : Fin (r+1)) := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
  let Y (i : Fin (r+1)) := A+T i
  have loads (i) : T i=∑j : Fin (d i),w (F ⟨i,j⟩) := sum_congr rfl (fun j _ => post i j)
  obtain ⟨mass,spread,low,tagged⟩ := ft
  simp only [←loads] at mass spread low tagged
  have totalT : A+∑i,T i=1 := by rw [mass]; exact rest
  have ts i : 0≤T i := sum_nonneg (fun j _ => (vp _).le)
  have den : 0<(r:ℝ)+1 := by positivity
  have floor i : g≤T i := by
    apply max_le (ts i)
    apply (div_le_iff₀ den).mpr
    have L := low i
    push_cast at L
    linarith only [L,rest]
  let hd := (Fin.castAddEmb (m+1) : Fin r ↪ Fin (r+(m+1)))
  have mem (j : Fin (r+(m+1))) : j∈matchedPositions hd ↔ j.val<r := mem_initial_heads _ _
  have cap j (h : j∉matchedPositions hd) : v j≤A := by
    apply order
    change r+0≤j.val
    exact le_of_not_gt (fun d => h ((mem j).2 d))
  have norm : (∑j,if j∈matchedPositions hd then 0 else v j)=1 := by
    simp_rw [mem]
    rw [Fin.sum_univ_add]
    simpa [Fin.val_castAdd,Fin.val_natAdd] using total
  obtain ⟨z,zp,root,lower⟩ := grouped_direct_physical_floor hr d f first v vp order A b g reserve bp
    (le_max_left _ _) head cap norm totalT floor
  refine ⟨Y,z,?_,?_,?_,zp,root,lower,?_⟩
  · intro i
    have L := low i
    push_cast at L
    have hT : T i≤∑j,T j := single_le_sum (s:=univ) (fun j _ => ts j) (mem_univ i)
    change 1/((r:ℝ)+1)≤A+T i ∧ A+T i≤1
    refine ⟨(div_le_iff₀ den).mpr ?_,by linarith only [hT,totalT]⟩
    nlinarith only [L,rest,mul_nonneg (Nat.cast_nonneg r : 0≤(r:ℝ)) (sub_nonneg.mpr BA)]
  · simp only [Y,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith only [totalT]
  · intro i j
    dsimp only [Y]
    linarith only [spread i j]
  · intro i
    exact congrArg (A+·) (tagged i)

theorem cyclic_direct_physical_floor {r m : ℕ} (hr : 2<r+1)
    (v : Fin (r+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (total : (∑j : Fin (m+1),v (j.natAdd r))=1) (b B : ℝ) (bp : 0<b)
    (head : ∀j : Fin r,b≤v (j.castAdd (m+1))) (Bpos : 0≤B)
    (bound : ∀j : Fin m,v (j.succ.natAdd r)≤B) (BA : B≤v ((0 : Fin (m+1)).natAdd r)) :
    let A := v ((0 : Fin (m+1)).natAdd r)
    let g := max 0 ((1-A-(r:ℝ)*B)/((r:ℝ)+1))
    ∃ (Y : Fin (r+1) → ℝ) (z : ℝ),
      (∀i,1/((r:ℝ)+1)≤Y i ∧ Y i≤1) ∧ (∑i,Y i)=1+(r:ℝ)*A ∧
      (∀i j,Y i≤Y j+B) ∧ 0<z ∧ (∑i,Y i/(z+2*Y i))=1 ∧
      min (b+(∑i : Fin (m+1),if r ≤ i.val then v (i.natAdd r) else 0))
        (1+(1+z)-(((1+z)-((r:ℝ)-1)*g)^2+((r:ℝ)-1)*g^2+A*(1+z))/b)≤x v r := by
  obtain ⟨Y,z,hY,hy,hs,hz,hroot,hx,_⟩ :=
    cyclic_direct_physical_floor_tagged hr v vp order total b B bp head Bpos bound BA
  exact ⟨Y,z,hY,hy,hs,hz,hroot,hx⟩

end
end VolumePaper.PairEnd
