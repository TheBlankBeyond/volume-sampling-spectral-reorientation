import VolumePaper.FixedEndPairFlatDouble
import VolumePaper.FixedEndPairFlatHartley

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.PairEnd
open scoped BigOperators

/-- All prescribed contrasts of an even group are used in their original
order. Its first column is exactly flat and every scaled noise diagonal is
at most (1+1/m) times the total contrast mass, where the group size is 2m. -/
theorem even_flat_completion (h : ℕ) (u : Fin (h+1+h)→ℝ) (pos : ∀ i,0≤u i) (anti : Antitone u) :
    ∃ Q : Square (h+1+h+1),Orthogonal Q ∧ (∀ i,Q i 0=1/Real.sqrt (h+1+h+1:ℕ)) ∧
      ∀ i,((h+1+h+1:ℕ):ℝ)*(∑ j,u j*(Q i j.succ)^2)≤(1+1/((h+1:ℕ):ℝ))*(∑ j,u j) := by
  let large (i : Fin (h+1)) := u (i.castAdd h)
  let small (i : Fin h) := u (Fin.natAdd (h+1) i)
  let m : ℝ := (h+1:ℕ)
  have mp : 0<m := by dsimp [m]; positivity
  have total : (∑ i,u i)=(∑ i,large i)+∑ i,small i := Fin.sum_univ_add u
  have S0 : 0≤∑ i,small i := sum_nonneg (fun j _ => pos _)
  let avg := (∑ j,large j)/m
  obtain ⟨A,Ao,Adiag⟩ := orientation_constant_diagonal large avg (by dsimp only [avg]; change _=m*_; field_simp [mp.ne'])
  have antiS : Antitone small := fun i j ij => anti (show Fin.natAdd (h+1) i≤Fin.natAdd (h+1) j from Nat.add_le_add_left ij _)
  obtain ⟨Q,ho,flat,calcD⟩ := doubled_flat_group h (allHartley h) A (all_hartley_orthogonal h) Ao (all_hartley_constant h) u
  have cap : m*zeroExtend small 0≤∑ j,u j := by
    by_cases k : 0<h
    · have le (i : Fin (h+1)) : zeroExtend small 0≤large i := by
        simp only [zeroExtend,dif_pos k]
        apply anti
        change i.val≤h+1+0
        omega
      have L := sum_le_sum (s:=univ) (fun i _ => le i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at L
      change m*zeroExtend small 0≤_ at L
      linarith only [L,total,S0]
    · have z : zeroExtend small 0=0 := by simp [zeroExtend,k]
      rw [z,mul_zero]
      exact sum_nonneg (fun j _ => pos _)
  refine ⟨Q,ho,flat,fun i => ?_⟩
  obtain ⟨j,qq⟩ := calcD i
  rw [qq]
  have L : ∑ k,large k*(A j k)^2=avg := by
    rw [←Adiag j,pairtail_orient_entry]
    exact sum_congr rfl (fun k _ => by ring)
  have E := (le_abs_self _).trans (all_hartley_diagonal small (fun k => pos _) antiS j)
  have g : zeroExtend small 0≤(∑j,u j)/m := (le_div_iff₀ mp).mpr (by rwa [mul_comm])
  have E0 : m*(∑ k,large k*(A j k)^2)=∑ k,large k := by rw [L]; dsimp [avg]; field_simp [mp.ne']
  change m*((∑ k,large k*(A j k)^2)+∑ k,small k*(allHartley h j k.succ)^2)≤(1+1/m)*(∑ j,u j)
  change m*(∑ k,small k*(allHartley h j k.succ)^2)-(∑ k,small k)≤zeroExtend small 0 at E
  calc
    _ ≤ (∑ j,u j)+zeroExtend small 0 := by linarith only [E0,E,total]
    _ ≤ (∑ j,u j)+(∑ j,u j)/m := add_le_add_right g _
    _ = _ := by ring

end VolumePaper.FixedEnd.PairLocal

