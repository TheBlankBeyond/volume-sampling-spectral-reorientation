import VolumePaper.PairEndFiveWeakPhysical
import VolumePaper.PairEndFixedCoreMerit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators
noncomputable section

/-- A common fixed core protects all pairs in a grouped spectral box.
The check is made on the lower head and tail corner, and on the upper
tail cap. Its physical conclusion retains the prescribed spectrum. -/
theorem fixed_group_box {m : ℕ} (d : Fin 3→ℕ)
    (f : (Fin 3 ⊕ (Σ i,Fin (d i)))≃Fin (2+m))
    (first : ∀ j : Fin 2,f (.inl j.castSucc)=j.castAdd m)
    (v : Fin (2+m)→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (A A0 α b : ℝ) (res : v (f (.inl (Fin.last 2)))=A)
    (Ab : 0≤A0) (Aa : A0≤A) (upper : A≤α) (bp : 0<b)
    (h : Fin 2→ℝ) (hp : ∀i,0<h i) (head : ∀i : Fin 2,h i≤v (i.castAdd m))
    (base : ∀i : Fin 2,b≤v (i.castAdd m)) (cap : ∀i,α≤h i)
    (T : Fin 3→ℝ) (Tp : ∀i,0≤T i)
    (loads : ∀ i,T i≤∑j : Fin (d i),v (f (.inr ⟨i,j⟩)))
    (tailCap : ∀ i,i∉matchedPositions (Fin.castAddEmb m : Fin 2 ↪ Fin (2+m)) → v i≤A)
    (mass : (∑i,if i∈matchedPositions (Fin.castAddEmb m : Fin 2 ↪ Fin (2+m)) then 0 else v i)=1)
    (V : Square 3) (Vorth : Orthogonal V)
    (det : ∀l : Fin 3,(V.submatrix l.succAbove Fin.castSucc).det≠0)
    (L : ℝ) (test : ∀l : Fin 3,
      let X := V.submatrix l.succAbove Fin.castSucc
      let w := fun i => V (l.succAbove i) (Fin.last 2)
      let Q := X⁻¹*(A0 • vecMulVec w w+diagonal (T ∘ l.succAbove))*X⁻¹ᵀ
      L≤1+fixedCoreMerit (diagonal h) Q α) :
    min (b+(∑ i : Fin m,if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0)) L≤Model.x v 2 := by
  let P (l : Fin 3) (Q : Square 2) : Prop :=
    let X := V.submatrix l.succAbove Fin.castSucc
    let w := fun i => V (l.succAbove i) (Fin.last 2)
    let T' i := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
    Q=X⁻¹*(A • vecMulVec w w+diagonal (T' ∘ l.succAbove))*X⁻¹ᵀ
  have inter (l : Fin 3) :
      let X := V.submatrix l.succAbove Fin.castSucc
      let w := fun i => V (l.succAbove i) (Fin.last 2)
      let t (i : Fin 3) := ∑j : Fin (d i), v (f (.inr ⟨i,j⟩))
      let G := A • vecMulVec w w+diagonal (t ∘ l.succAbove)
      X.det≠0 ∧ P l (X⁻¹*G*X⁻¹ᵀ) :=
    ⟨det l,rfl⟩
  refine FiveWeak.prescribed_physical_comparisons d f first v vp ord A b res bp base tailCap mass
    P V Vorth inter L ?_
  intro l Q _ hQ
  let X := V.submatrix l.succAbove Fin.castSucc
  let w := fun i => V (l.succAbove i) (Fin.last 2)
  let t := T ∘ l.succAbove
  let U := (fun i => ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))) ∘ l.succAbove
  have cmp := fixed_core_coord_box X w t U A A0 α Ab Aa upper
    (fun i => Tp _) (fun i => loads _) (fun i => v (i.castAdd m)) h hp head cap
  change Q=X⁻¹*(A • vecMulVec w w+diagonal U)*X⁻¹ᵀ at hQ
  rw [add_sub_assoc]
  change L≤1+fixedCoreMerit (diagonal (fun i : Fin 2 => v (i.castAdd m))) Q A
  apply (test l).trans
  dsimp only at cmp
  rw [←hQ] at cmp
  exact add_le_add_right cmp 1

#print axioms fixed_group_box
end
end VolumePaper.PairEnd
