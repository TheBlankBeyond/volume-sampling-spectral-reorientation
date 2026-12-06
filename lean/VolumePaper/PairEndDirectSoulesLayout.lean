import VolumePaper.PairEndDirectSoulesOrbit
import VolumePaper.PairEndDirectCyclic
import Mathlib.Data.Fin.Tuple.Sort

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- The binary Soules protector on the actual spectrum and original labels,
after alternating the tail and sorting within each of the two children. -/
theorem physical_soules_layout {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑j : Fin (m+1),v (j.natAdd 2))=1) :
    let h₀ := (0 : Fin 2).castAdd (m+1)
    let h₁ := (1 : Fin 2).castAdd (m+1)
    let b := v h₁
    let A := v ((0 : Fin (m+1)).natAdd 2)
    let aux := fun j => if j=h₀ then b else v j
    ∃ (O : Square (2+(m+1))) (label : Fin (2+(m+1)) → Fin 2) (s t : ℝ),
      Orthogonal O ∧ 0<s ∧ 0<t ∧ s^2+t^2=1 ∧ |s^2-t^2|≤A/(1+2*b) ∧
      (∀i,0<O i h₀) ∧ (∀i j,0≤orientation aux O i j) ∧
      (∀i,orientation aux O i i=(1+2*b)*(O i h₀)^2) ∧
      (∀i j,label i≠label j → orientation aux O i j=0) ∧
      (∀i,O i h₁/O i h₀=if label i=0 then t/s else -s/t) := by
  let h₀ := (0 : Fin 2).castAdd (m+1)
  let h₁ := (1 : Fin 2).castAdd (m+1)
  let b := v h₁
  let tail (j : Fin (m+1)) := v (j.natAdd 2)
  let A := tail 0
  have ap : 0<A := vp _
  have bp : 0<b := vp _
  have ord : Antitone tail := fun i j h => order (by simpa using h)
  obtain ⟨d,F,ft⟩ := sharp_cyclic_layout (N:=2) (by decide) A tail (fun j => (vp _).le) ord ap.le
    (fun j => ord (Fin.zero_le j))
  let sigma (i : Fin 2) := Tuple.sort (fun j : Fin (d i) => -tail (F ⟨i,j⟩))
  let G := (Equiv.sigmaCongrRight sigma).trans F
  let f := (Equiv.sumCongr (Equiv.refl (Fin 2)) G).trans finSumFinEquiv
  let e := (pileAxes d).symm.trans f
  let u (i : Fin 2) (j : Fin (d i)) := tail (F ⟨i,sigma i j⟩)
  have up i j : 0<u i j := vp _
  have um i : Antitone (u i) := fun j k h => neg_le_neg_iff.mp
    (Tuple.monotone_sort (fun z : Fin (d i) => -tail (F ⟨i,z⟩)) h)
  have cap i j : u i j≤b := order (by change 1≤2+_;omega)
  have sort i : Antitone (Fin.cons b (u i) : Fin (d i+1) → ℝ) := by
    intro j k
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k
    · exact fun _ => le_rfl
    · exact fun _ => cap _ _
    · intro h;change j.val+1≤0 at h;omega
    · intro h;exact um _ (Fin.succ_le_succ_iff.mp h)
  have sums i : (∑j,u i j)=(∑j : Fin (d i),tail (F ⟨i,j⟩)) := Equiv.sum_comp (sigma i) (fun j => tail (F ⟨i,j⟩))
  have src : (∑i,∑j,u i j)=1 := by simp_rw [sums]; exact ft.1.trans mass
  have spread i j : (∑k,u i k)≤(∑k,u j k)+A := by rw [sums,sums];exact ft.2.1 i j
  obtain ⟨O,s,t,ho,sp,tp,norm,imb,pos,nn,di,cross,left,right⟩ := soules_binary_orbit d e f b A bp u up sort src spread
  let label (i : Fin (2+(m+1))) := (e.symm i).1
  let aux := fun j => if j=h₀ then b else v j
  have haux : (fun j => (f.symm j).elim (fun _ => b) (fun q => u q.1 q.2))=aux := by
    ext j;obtain ⟨z,rfl⟩ := f.surjective j
    cases z with
    | inl i =>
      rw [Equiv.symm_apply_apply]
      change b=if f (.inl i)=h₀ then b else v (f (.inl i))
      rw [show f (.inl i)=i.castAdd (m+1) from rfl]
      fin_cases i
      · change b=if h₀=h₀ then b else v h₀
        rw [if_pos rfl]
      · rw [if_neg (by intro eh;have z:=congrArg Fin.val eh;change 1=0 at z;omega)];rfl
    | inr z =>
      have miss : f (.inr z)≠h₀ := fun eq => by
        have h := congrArg Fin.val eq;change 2+_=0 at h;omega
      simp only [Equiv.symm_apply_apply,Sum.elim_inr,aux,if_neg miss];rfl
  rw [haux] at nn di cross
  refine ⟨O,label,s,t,ho,sp,tp,norm,imb,pos,nn,di,?_,?_⟩
  · intro i j hij
    obtain ⟨⟨u,a⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨v,z⟩,rfl⟩ := e.surjective j
    simp only [label,Equiv.symm_apply_apply] at hij
    have alternatives (k : Fin 2) : k=0 ∨ k=1 := by fin_cases k <;> decide
    rcases alternatives u with rfl|rfl <;> rcases alternatives v with rfl|rfl
    · exact False.elim (hij rfl)
    · exact cross a z
    · have sym := (orientation_posDef aux (fun j => by dsimp [aux];split <;> first | exact bp | apply vp) O ho).isHermitian
      exact (congrFun (congrFun sym.eq (e ⟨0,z⟩)) (e ⟨1,a⟩)).trans (cross z a)
    · exact False.elim (hij rfl)
  · intro i
    obtain ⟨⟨u,a⟩,rfl⟩ := e.surjective i
    simp only [label,Equiv.symm_apply_apply]
    fin_cases u
    · exact left a
    · exact right a

end
end VolumePaper.PairEnd

