import VolumePaper.PairEndCappedVertices
import VolumePaper.PairEndFiniteSmallLoads

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

def boxResidual (X : FiveBox) : ℤ := max 0 (S-X.base.a1-X.base.j1-X.f1)
def vertexBase (X : FiveBox) : Fin 3→ℤ := ![X.base.j0,X.f0,0]
def vertexLoad (X : FiveBox) (i j : Fin 5) (k : Fin 3) : ℤ :=
  vertexBase X k+vertexExtra X.f1 (boxResidual X) i j k

theorem physical_vertex_loads {r : ℕ} (small : r≤4)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : ∑i,spectralTail v i=1) (X : FiveBox)
    (inx : fiveInside X (spectralPoint v) (spectralTail v 2)) :
    ∃ c : Fin 5×Fin 5→ℝ, (∀s,0≤c s) ∧ (∑s,c s)=1 ∧
      (∀i j,0<c (i,j) → vertexValid X.f1 (boxResidual X) i j) ∧
      ∀k,(∑s,c s*realUnit (vertexLoad X s.1 s.2 k))≤residualBin (spectralTail v) k := by
  let w := spectralTail v
  let z := padSeven w
  let R := boxResidual X
  have wp i : 0≤w i := (vp _).le
  have wo : Antitone w := fun _ _ h=>ord (Nat.add_le_add_left h _)
  have zo := pad_seven_order w wp wo
  have zp := pad_seven_nonneg w wp
  have ma := (pad_seven_sum small w id rfl).trans mass
  change (∑i,z i)=1 at ma
  rw [Fin.sum_univ_seven] at ma
  have s0 : z 0=w 0 := by simp [z,padSeven]
  have s1 : z 1=w 1 := by simp [z,padSeven]
  have s2 : z 2=w 2 := by
    simp [z,padSeven]
    congr 1
  obtain ⟨al,au⟩ := enclosed_real inx.1.2.2.1
  obtain ⟨jl,ju⟩ := enclosed_real inx.1.2.2.2
  obtain ⟨fl,fu⟩ := enclosed_real inx.2
  change w 0≤realUnit X.base.a1 at au
  change realUnit X.base.j0≤w 1 at jl
  change w 1≤realUnit X.base.j1 at ju
  change realUnit X.f0≤w 2 at fl
  change w 2≤realUnit X.f1 at fu
  have rp : 0≤R := le_max_left _ _
  have hw : 0<w 2 := vp _
  have hp : (0:ℝ)<X.f1 := by
    change w 2≤(X.f1:ℝ)/(S:ℝ) at fu
    have h := (lt_div_iff₀ fixedScale_pos).mp (hw.trans_le fu)
    simpa only [zero_mul] using h
  have bound : realUnit R≤z 3+z 4+z 5+z 6 := by
    rw [s0,s1,s2] at ma
    simp only [R,boxResidual,realUnit_max,realUnit_zero,realUnit_sub,realUnit_scale]
    exact max_le (by linarith only [zp 3,zp 4,zp 5,zp 6]) (by linarith only [ma,au,ju,fu])
  have scaled : (R:ℝ)≤(S:ℝ)*z 3+(S:ℝ)*z 4+(S:ℝ)*z 5+(S:ℝ)*z 6 := by
    have h := (div_le_iff₀ fixedScale_pos).mp bound
    linarith only [h]
  have h0 : (S:ℝ)*z 3≤(X.f1:ℝ) := by
    have h := (le_div_iff₀ fixedScale_pos).mp fu
    have q := zo (show (2:Fin 7)≤3 by decide)
    change z 3≤z 2 at q
    rw [s2] at q
    nlinarith only [h,mul_le_mul_of_nonneg_left q fixedScale_pos.le]
  obtain ⟨p,pp,pt,bal,limits⟩ := four_residual_heights (X.f1:ℝ) (R:ℝ)
    ((S:ℝ)*z 3) ((S:ℝ)*z 4) ((S:ℝ)*z 5) ((S:ℝ)*z 6) hp (by exact_mod_cast rp) h0
    (mul_le_mul_of_nonneg_left (zo (show (3:Fin 7)≤4 by decide)) fixedScale_pos.le)
    (mul_le_mul_of_nonneg_left (zo (show (4:Fin 7)≤5 by decide)) fixedScale_pos.le)
    (mul_le_mul_of_nonneg_left (zo (show (5:Fin 7)≤6 by decide)) fixedScale_pos.le)
    (mul_nonneg fixedScale_pos.le (zp 6)) scaled
  obtain ⟨c,cp,ct,mark,lower⟩ := capped_vertex_mixture X.f1 R p (by exact_mod_cast hp) pp pt bal
  refine ⟨c,cp,ct,mark,?_⟩
  intro k
  have e (i j) : realUnit (vertexLoad X i j k)=realUnit (vertexBase X k)+(vertexExtra X.f1 R i j k:ℝ)/(S:ℝ) := realUnit_add _ _
  simp_rw [e,mul_add,←mul_div_assoc]
  rw [sum_add_distrib,←sum_mul,ct,one_mul,←sum_div]
  have lower' := div_le_div_of_nonneg_right ((lower k).trans (limits k)) fixedScale_pos.le
  apply (add_le_add_right lower' (realUnit (vertexBase X k))).trans
  obtain ⟨l0,l1,l2⟩ := pad_seven_residue small w
  change residualBin w 0=z 1+z 4 at l0
  change residualBin w 1=z 2+z 5 at l1
  change residualBin w 2=z 3+z 6 at l2
  rw [s1] at l0
  rw [s2] at l1
  fin_cases k
  · change realUnit X.base.j0+(S:ℝ)*z 4/S≤residualBin w 0
    rw [mul_div_cancel_left₀ _ fixedScale_pos.ne',l0];linarith only [jl]
  · change realUnit X.f0+(S:ℝ)*z 5/S≤residualBin w 1
    rw [mul_div_cancel_left₀ _ fixedScale_pos.ne',l1];linarith only [fl]
  · change realUnit 0+((S:ℝ)*z 3+(S:ℝ)*z 6)/S≤residualBin w 2
    rw [←mul_add,mul_div_cancel_left₀ _ fixedScale_pos.ne',realUnit_zero,zero_add,l2]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
