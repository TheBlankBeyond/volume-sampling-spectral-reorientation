import VolumePaper.MultiEndWishartIndependentRadii
import VolumePaper.MultiEndWishartTangent

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

def zeroExtend {r : ℕ} (v : Fin r→ℝ) (k : ℕ) : ℝ := if h : k<r then v ⟨k,h⟩ else 0

theorem rectangular_chi_gram (s r : ℕ) (d u : Fin r→ℝ) :
    (rectangularChiStair s r d u)ᵀ*rectangularChiStair s r d u=
      (squareChiStair r (zeroExtend d) (zeroExtend u))ᵀ*squareChiStair r (zeroExtend d) (zeroExtend u) := by
  classical
  let e : Fin r ↪ Fin (s+r) := ⟨fun i=>⟨i.val,by omega⟩,fun _ _ z=>Fin.ext (congrArg (Fin.val (n:=s+r)) z)⟩
  let R := rectangularChiStair s r d u
  let B := squareChiStair r (zeroExtend d) (zeroExtend u)
  have matchRow (i j : Fin r) : R (e i) j=B i j := by
    dsimp [R,B,e,rectangularChiStair,squareChiStair]
    rw [zeroExtend,dif_pos i.isLt,zeroExtend,dif_pos i.isLt]
    split_ifs <;> simp_all [Fin.ext_iff]
  have absent (i : Fin (s+r)) (out : i∉univ.map e) (j : Fin r) : R i j=0 := by
    have late : r ≤ i.val := by
      by_contra! low
      exact out (mem_map.mpr ⟨⟨i.val,low⟩,mem_univ _,Fin.ext rfl⟩)
    simp [R,rectangularChiStair,show i.val≠j.val by omega,show i.val+1≠j.val by omega]
  ext i j
  change (∑k,R k i*R k j)=∑k,B k i*B k j
  rw [←sum_subset (subset_univ (univ.map e)) (fun k _ h=>by rw [absent k h,zero_mul]),sum_map]
  simp only [matchRow]

theorem rectangular_chi_trace_support {s r : ℕ} {d u : Fin r→ℝ} (dp : ∀i,0<d i)
    (up : ∀i,i.val+1<r→0<u i) (w : Fin r→Fin r→ℝ) (wn : ∀i j,0≤w i j) :
    (∑i,∑j,if i≤j then w i j*(1+chiPathLog (zeroExtend d) (zeroExtend u) i.val j.val-log (w i j)) else 0)≤
      ((rectangularChiStair s r d u)ᵀ*rectangularChiStair s r d u)⁻¹.trace := by
  rw [rectangular_chi_gram]
  have trace (B : Square r) : (Bᵀ*B)⁻¹.trace=(B*Bᵀ)⁻¹.trace := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,trace_mul_comm]
  rw [trace]
  apply square_wishart_trace_support _ _ w wn
  · intro i h
    simpa [zeroExtend,h] using dp ⟨i,h⟩
  · intro i h
    have fit : i<r := by omega
    simpa [zeroExtend,fit] using up ⟨i,fit⟩ h

#print axioms rectangular_chi_trace_support
end VolumePaper.MultiEnd

