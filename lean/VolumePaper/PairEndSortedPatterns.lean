import VolumePaper.PairEndSortedBulk

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model Hartley
open scoped BigOperators

def leadingThree {n : ℕ} (w : Fin n → ℝ) (hn : 3≤n) (i : Fin 3) : ℝ := w (Fin.castLE hn i)
def diffuseSlice {n : ℕ} (w : Fin n → ℝ) (r d : ℕ) (hs : 3+r+d=n) (i : Fin d) : ℝ :=
  w ⟨3+r+i.val,by have := i.isLt; omega⟩

/-- True finite ordered spectra, with an arbitrary prefix reserve and an
odd group size, force one of finitely many adverse patterns with explicit
uniform mass errors. No orientation or spectral allocation is assumed. -/
theorem sorted_block_obstruction {k R D h : ℕ} (hN : 3+R+D=k+2) (hD : 0<D)
    (hK : 3*(2*h)≤D) (hS : 3*(2*h+1)<k+2)
    (w : Fin (k+2) → ℝ) (hw : ∀i,0<w i) (htotal : ∑i,w i=1) (ho : Antitone w)
    (Q : Square 3) (hQ : Orthogonal Q) :
    let N := k+2
    let K := 2*h
    let B : ℝ := (K+1:ℕ)
    let S := N-3*(K+1)
    let a := leadingThree w (by omega)
    let β := diffuseSlice w R D hN
    let A := (K:ℝ)/D*(∑i,β i)
    let δ := β ⟨0,hD⟩
    let C := orientation a Q
    ∃ m : Fin 3 → ℝ,∃ Z : ℝ,(∀g,|m g-A|≤3*δ) ∧
      |Z-(1-(∑i,a i)-3*A)|≤6*δ ∧
      ∃l z : Region,BadPair (x (fun i => (w i)⁻¹) k/B)
        (regionDiag C m (B*(Z/S)) l) (regionDiag C m (B*(Z/S)) z) (regionOff C m l z) := by
  classical
  let a := leadingThree w (show 3≤k+2 by omega)
  let β := diffuseSlice w R D hN
  let G (g : Fin 3) (i : Fin (2*h)) := β (groupOrder hD hK g i)
  let u g := zeroExtend (G g)
  have hb i : 0≤β i := (hw _).le
  have hβ : Antitone β := fun i j hi => ho (show (⟨3+R+i.val,by omega⟩ : Fin (k+2))≤⟨3+R+j.val,by omega⟩
    from Nat.add_le_add_left hi _)
  have hU g : Antitone (u g) := zeroExtend_antitone (fun _ => hb _) (hβ.comp_monotone (groupOrder hD hK g).monotone)
  have h₀ g t : 0≤u g t := by dsimp [u,zeroExtend]; split <;> first | exact hb _ | exact le_rfl
  obtain ⟨S,E',hSc,hE'⟩ := diffuse_primary_permutation hD hK R
  let E := E'.trans (finCongr hN)
  have ep (x : Cell (2*h)) : w (E (.inl x))=cellWeights a (fun g j => u g j) x := by
    rcases x with ⟨l,g⟩
    change w (Fin.cast hN (E' (.inl (l,g))))=_
    rw [hE']
    refine Fin.cases ?_ (fun z => ?_) l
    · rfl
    · change _=zeroExtend (G g) z
      rw [zeroExtend,dif_pos z.isLt]
      rfl
  let Z := ∑i : Fin S,w (E (.inr i))
  have SUM : (∑g,a g)+(∑g,∑i,G g i)+Z=1 := by
    have sum := E.sum_comp w
    rw [htotal,Fintype.sum_sum_type] at sum
    change (∑x : Cell (2*h),w (E (.inl x)))+Z=1 at sum
    simp only [ep,Fintype.sum_prod_type] at sum
    rw [Fin.sum_univ_succ,Finset.sum_comm (f:=fun (i : Fin (2*h)) (g : Fin 3) =>
      cellWeights a (fun g j => u g j) (i.succ,g))] at sum
    simpa [cellWeights,u,zeroExtend] using sum
  let A := ((2*h:ℕ):ℝ)/D*(∑i,β i)
  let δ := β ⟨0,hD⟩
  let m (g : Fin 3) := diffuseCap h (u g)
  have H (g : Fin 3) := sorted_group_bounds hD hK β hb hβ g
  have hMass : |(∑g,∑i,G g i)-3*A|≤6*δ := by
    have hh : 3*A=∑_ : Fin 3,A := by simp
    rw [hh,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun g _ => (H g).1)).trans_eq (by simp [δ]; ring))
  have hs : S=k+2-3*(2*h+1) := by omega
  obtain ⟨l,z,Hbad⟩ := finite_block_obstruction (by omega : 0<S) E w hw a u hU h₀ ep Q hQ
  refine ⟨m,Z,fun g => (H g).2,?_,l,z,?_⟩
  · change |Z-(1-(∑i,a i)-3*A)|≤6*δ
    have h := abs_le.mp hMass
    exact abs_le.mpr ⟨by linarith only [h.2,SUM],by linarith only [h.1,SUM]⟩
  · simpa only [←hs] using Hbad

end VolumePaper.PairEnd
