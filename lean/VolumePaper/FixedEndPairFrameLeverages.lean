import VolumePaper.FixedEndPairFrameMoments
import VolumePaper.FixedEndPairBalancedLimits
import VolumePaper.PairSharp
import VolumePaper.DesignBasis

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar VolumePaper.Model Finset Matrix
open scoped BigOperators

/-- Express the actual lower guarantee of a two-column frame as a
pointwise polynomial inequality, including coincident and singular pairs. -/
theorem frame_pair_polynomial {n : ℕ} (U : RMat n 2) (G : ℝ) (bound : (n:ℝ)*G≤basisCost U) :
    ∀i j,(n:ℝ)*G*minor (U · 0) (U · 1) i j≤lev (U · 0) (U · 1) i+lev (U · 0) (U · 1) j := by
  classical
  intro i j
  let r := lev (U · 0) (U · 1)
  let w := minor (U · 0) (U · 1) i j
  have rn k : 0≤r k := by dsimp [r,lev]; positivity
  change (n:ℝ)*G*w≤r i+r j
  by_cases zero : w=0
  · rw [zero,mul_zero]
    exact add_nonneg (rn i) (rn j)
  have wp : 0<w := (sq_nonneg _).lt_of_ne' zero
  have ne : i≠j := by rintro rfl; apply zero; simp [w,minor,mul_comm]
  have rp : 0<r i+r j := by
    by_contra! h
    have ei : r i=0 := by linarith [rn i,rn j]
    dsimp [r,lev] at ei
    have a : U i 0=0 := by nlinarith only [ei,sq_nonneg (U i 1)]
    have b : U i 1=0 := by nlinarith only [ei,sq_nonneg (U i 0)]
    exact zero (by simp [w,minor,a,b])
  let J : Finset (Fin n) := {i,j}
  have eq : (gram U J)⁻¹.trace=(r i+r j)/w := by
    simpa [J,r,w,ridgeCost,PairSharp.rowCost] using PairSharp.ridge_pair U i j ne (0:ℝ)
  have nz : (gram U J).det≠0 := by
    intro h
    have z : (gram U J)⁻¹=0 := by simp [Matrix.inv_def,h]
    rw [z,Matrix.trace_zero] at eq
    exact (div_pos rp wp).ne eq
  exact (le_div_iff₀ wp).mp (bound.trans ((Design.basisCost_le_of_basis U J (by simp [J,ne]) nz).trans_eq eq))

/-- The squared mass error bounds the loss of the balanced score from 4/3. -/
theorem balanced_frame_deficit {n : ℕ} (hn : 4≤n) :
    let x := PairEnd.occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))
    0≤1/3-x ∧ 1/3-x≤4/(3*(n:ℝ)^2) := by
  let N : ℝ := n
  let p : ℝ := (singletonCount n:ℝ)/N
  let h : ℝ := (doubleCount n:ℝ)/N
  let x := PairEnd.occupancyRoot h p
  obtain ⟨cp,ch,mass,_,_,_,_⟩ := balanced_counts n (by omega)
  have N4 : (4:ℝ)≤N := by dsimp [N]; exact_mod_cast hn
  have Np : 0<N := by linarith
  have mass' : 2*h+p=1 := by
    dsimp [h,p]; field_simp [Np.ne']
    dsimp [N]; exact_mod_cast (show 2*doubleCount n+singletonCount n=n by omega)
  have hp : 0<h := div_pos (Nat.cast_pos.mpr ch) Np
  have pp : 0<p := div_pos (Nat.cast_pos.mpr cp) Np
  have gap := (occupancy_root_deficit hp pp mass').2.2
  change 1/3-x≤3*(p-1/3)^2 at gap
  have spread : |p-1/3|≤2/(3*N) := (count_frequency_bound n (by omega)).1
  have sqr := sq_le_sq' (neg_le_of_abs_le spread) (le_of_abs_le spread)
  have err : 3*(p-1/3)^2 ≤ 4/(3*N^2) := by
    calc
      _ ≤ 3*(2/(3*N))^2 := by gcongr
      _ = _ := by field_simp; ring
  have gap' := gap.trans err
  exact ⟨(occupancy_root_deficit hp pp mass').2.1,gap'⟩

/-- Finite uniform variance and individual row bounds from the balanced
three-bin frame guarantee, with no fitted constants or implicit onset. -/
theorem physical_leverage_concentration {n : ℕ} (hn : 4≤n) (U : RMat n 2) (hU : Parseval U)
    (G : ℝ) (balanced : 1+PairEnd.occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))≤G)
    (bound : (n:ℝ)*G≤basisCost U) :
    let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
    (∑i,(t i-1)^2)≤4/(n:ℝ) ∧ (∀i,(t i-1)^2≤4/(n:ℝ)) := by
  let N : ℝ := n
  let p : ℝ := (singletonCount n:ℝ)/N
  let h : ℝ := (doubleCount n:ℝ)/N
  let x := PairEnd.occupancyRoot h p
  let t := fun i => N*lev (U · 0) (U · 1) i/2
  let V := ∑i,(t i-1)^2
  have N4 : (4:ℝ)≤N := by dsimp [N]; exact_mod_cast hn
  have Np : 0<N := by linarith
  have gap' : 1/3-x≤4/(3*N^2) := (balanced_frame_deficit hn).2
  have xlow : 1/4≤x := by
    have e : (4:ℝ)/(3*N^2)≤1/12 := (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr N4) (show 0≤N+4 by linarith)])
    linarith only [gap',e]
  change 1+x≤G at balanced
  have vbound := frame_leverage_variance (n:=n) (by omega) (U · 0) (U · 1)
    (by simpa using PairSharp.gram_entries hU 0 0) (by simpa using PairSharp.gram_entries hU 1 1)
    (by simpa using PairSharp.gram_entries hU 0 1) G (by linarith only [balanced,xlow]) (frame_pair_polynomial U G bound)
  change 4*(G-1)*V≤N*(4-3*G) at vbound
  have V0 : 0≤V := sum_nonneg (fun _ _ => sq_nonneg _)
  have Vupper : V≤4/N := by
    calc
      _ ≤ 4*(G-1)*V := by nlinarith only [mul_nonneg (show 0≤4*(G-1)-1 by linarith only [balanced,xlow]) V0]
      _ ≤ N*(4-3*G) := vbound
      _ ≤ N*(4/N^2) := by
        apply mul_le_mul_of_nonneg_left _ Np.le
        have z : 3*(4/(3*N^2))=4/N^2 := by ring
        nlinarith only [gap',balanced,z]
      _ = _ := by field_simp <;> ring
  exact ⟨Vupper,fun i => (Finset.single_le_sum (fun j _ => sq_nonneg (t j-1)) (mem_univ i)).trans Vupper⟩

end VolumePaper.FixedEnd.PairLocal

