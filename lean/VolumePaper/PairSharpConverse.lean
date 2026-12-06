import VolumePaper.PairSharpGeometry

namespace VolumePaper.PairSharp
open VolumePaper.Model Finset
noncomputable section
set_option maxHeartbeats 1400000

/-- The three explicit equiangular lines, with independent signs and
a common planar rotation. The factor √(2n) sets the displayed widths. -/
def TriangularRows {n : ℕ} (U : RMat n 2) : Prop :=
  ∃ A B : ℝ, ∃ c : Fin n → Fin 3, ∃ s : Fin n → ℝ,
    A^2+B^2=2*n ∧ (∀ g, 3*(univ.filter (fun i => c i=g)).card=n) ∧
    ∀ i, s i ^ 2=1 ∧ A*U i 0+B*U i 1=s i*lineWidth (c i) ∧
      A*U i 1-B*U i 0=s i*lineWidth (c i)*lineSlope (c i)

private theorem length_core (g : Fin 3) :
    (lineWidth g)^2 + (lineWidth g*lineSlope g)^2=4 := by
  fin_cases g <;> norm_num [lineWidth,lineSlope,Real.sq_sqrt]

private theorem area_core (g k : Fin 3) :
    (lineWidth g*lineWidth k*(lineSlope k-lineSlope g))^2 ≤ 12 := by
  have hh := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  fin_cases g <;> fin_cases k <;> norm_num [lineWidth,lineSlope] <;> nlinarith only [hh]

theorem triangular_guarantee {n : ℕ} (hn : 0<n) {t : ℝ} (ht : 0<t)
    (U : RMat n 2) (hU : TriangularRows U) (i j : Fin n) : F n t ≤ rowCost U i j t := by
  obtain ⟨A,B,c,s,hAB,_,H⟩ := hU
  let N : ℝ := n
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  let L := VolumePlanar.lev (U · 0) (U · 1)
  let w := VolumePlanar.minor (U · 0) (U · 1)
  let X := fun k => A*U k 0+B*U k 1
  let Y := fun k => A*U k 1-B*U k 0
  have hX k : X k=s k*lineWidth (c k) := (H k).2.1
  have hY k : Y k=s k*lineWidth (c k)*lineSlope (c k) := (H k).2.2
  have norm k : L k=2/N := by
    have z : (2*N)*L k=4 := calc
      _ = X k^2+Y k^2 := by change (2*(n:ℝ))*_=_; rw [← hAB]; dsimp [L,VolumePlanar.lev,X,Y]; ring
      _ = s k^2*(lineWidth (c k)^2+(lineWidth (c k)*lineSlope (c k))^2) := by rw [hX,hY]; ring
      _ = 4 := by rw [(H k).1,length_core,one_mul]
    apply (eq_div_iff hN.ne').2; linarith only [z]
  have denSq : (2*N)^2*w i j=
      (lineWidth (c i)*lineWidth (c j)*(lineSlope (c j)-lineSlope (c i)))^2 := calc
    _ = (X i*Y j-Y i*X j)^2 := by
      change (2*(n:ℝ))^2*_=_; rw [← hAB]; dsimp [w,VolumePlanar.minor,X,Y]; ring
    _ = s i^2*s j^2*(lineWidth (c i)*lineWidth (c j)*(lineSlope (c j)-lineSlope (c i)))^2 := by
      rw [hX,hX,hY,hY]; ring
    _ = _ := by rw [(H i).1,(H j).1]; ring
  have bound : w i j ≤ 3/N^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hN)).2
    nlinarith only [denSq,area_core (c i) (c j)]
  have wnon : 0 ≤ w i j := sq_nonneg _
  change F n t ≤ (2*t+L i+L j)/(t^2+t*(L i+L j)+w i j)
  rw [norm,norm]
  calc
    _ = (2*t+2/N+2/N)/(t^2+t*(2/N+2/N)+3/N^2) := by
      unfold F
      change (2*N^2*t+4*N)/(N^2*t^2+4*N*t+3)=_
      field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Complete classification of the sharp physical frames, in both directions. -/
theorem frame_eq_iff_triangular {n : ℕ} (hn : 2≤n) {t : ℝ} (ht : 0<t)
    (U : RMat n 2) (hU : Parseval U) : ridgeMinimum U t=F n t ↔ TriangularRows U := by
  constructor
  · intro he
    apply classified_rows hn ht U hU
    intro i j hij
    rw [← he]; exact minimum_le_pair U i j hij t
  · intro hg
    apply le_antisymm (minimum_upper (by omega) U hU ht)
    unfold ridgeMinimum
    refine le_csInf ?_ ?_
    · obtain ⟨I,hI,_⟩ := ProjectorLimit.parseval_hasBasis U hU
      exact ⟨_,I,hI,rfl⟩
    · rintro _ ⟨J,hJ,rfl⟩
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hJ
      rw [ridge_pair U i j hij]
      exact triangular_guarantee (by omega) ht U hg i j

end
end VolumePaper.PairSharp
