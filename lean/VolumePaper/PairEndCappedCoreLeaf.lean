import VolumePaper.PairEndCappedPhysicalLoads
import VolumePaper.PairEndWeightedCoreCorner
import VolumePaper.PairEndFiniteSmallCoreLeaf

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset Matrix VolumePaper.Model
noncomputable section

def cappedCoreCheck (X : FiveBox) (core : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) : Bool :=
  decide (∀i j,vertexValid X.f1 (boxResidual X) i j →
    FiveSpectral.coreCheckCorner (coreBox X) core (fun k=>FiveSpectral.q (vertexLoad X i j k)) K=true)

theorem capped_core_leaf {r : ℕ} (small : r≤4)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (X : FiveBox) (dom : boxDomain X.base) (inx : fiveInside X (spectralPoint v) (spectralTail v 2))
    (den : 0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(fiveMoments 4 X.base X.f0).lower))
    (core : Matrix (Fin 3) (Fin 3) ℤ) (chk : cappedCoreCheck X core (waterBudget 4 X)=true)
    (miss : waterBudget 4 X≤X.base.b0+(bounds X.base).miss) : 7/9+2/(9*(7:ℝ))<rho v 2 := by
  classical
  have tests := of_decide_eq_true chk
  obtain ⟨c,c0,ct,mark,cb⟩ := physical_vertex_loads small v vp ord mass X inx
  obtain ⟨s₀,wit⟩ : ∃s,0<c s := by
    by_contra! h
    have eq s := le_antisymm (h s) (c0 s)
    simp only [eq,sum_const_zero] at ct
    norm_num at ct
  let tag (s : Fin 5×Fin 5) := if 0<c s then s else s₀
  let loads (s : Fin 5×Fin 5) (k : Fin 3) := FiveSpectral.q (vertexLoad X (tag s).1 (tag s).2 k)
  have ok s : FiveSpectral.coreCheckCorner (coreBox X) core (loads s) (waterBudget 4 X)=true := by
    dsimp only [loads,tag]
    split
    · next h => exact tests _ _ (mark s.1 s.2 h)
    · exact tests _ _ (mark s₀.1 s₀.2 wit)
  have eq (s k) : c s*(loads s k:ℝ)=c s*realUnit (vertexLoad X s.1 s.2 k) := by
    dsimp only [loads,tag]
    split
    · rw [coreUnit]
    · next h => rw [le_antisymm (le_of_not_gt h) (c0 s)];simp
  have L := fixed_weighted_corner v vp ord mass X (waterBudget 4 X) loads core ok c c0 ct
    (enclosed_real inx.1.1).1 (enclosed_real inx.1.2.1).2 (enclosed_real inx.1.2.2.1).1 (enclosed_real inx.1.2.2.1).2
    (fun i=>by simp only [eq];exact cb i)
  change min (realUnit X.base.b0+∑i : Fin (r+3),if (2:ℕ) ≤ i.val then spectralTail v i else 0) (realUnit (waterBudget 4 X))≤x v 2 at L
  rw [tail_remainder _ mass] at L
  have f := (physical_spectral_point_domain v vp ord mass).2.2.2.2.2.2.2
  have m := box_missing_mass X.base (spectralPoint v) inx.1 f
  have rep := realUnit_mono miss
  rw [realUnit_add] at rep
  have x' := (le_min (rep.trans (add_le_add_right m _)) le_rfl).trans L
  have b := water_budget_bound (d:=4) (by decide) small v vp ord mass X dom inx den
  have yp := universal_y_positive (by omega : 2<2+(r+3)) v vp
  apply (lt_div_iff₀ yp).mpr
  linarith only [b,x']

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
