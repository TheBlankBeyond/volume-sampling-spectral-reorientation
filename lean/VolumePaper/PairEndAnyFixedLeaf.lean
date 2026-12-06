import VolumePaper.PairEndFiniteSmallCoreLeaf

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Matrix Finset VolumePaper.Model
noncomputable section

def basicCornerLoads (d : ℕ) (X : FiveBox) : Fin 3→ℤ :=
  let g := fiveFloor (d+3) X.base X.f1
  ![max X.base.j0 g,max X.f0 g,g]

theorem basic_corner_loads_sound {r d : ℕ} (size : r≤d)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (X : FiveBox) (inx : fiveInside X (spectralPoint v) (spectralTail v 2)) (k : Fin 3) :
    realUnit (basicCornerLoads d X k)≤residualBin (spectralTail v) k := by
  let w := spectralTail v
  obtain ⟨fl,fu⟩ := enclosed_real inx.2
  have jl : realUnit X.base.j0≤w 1 := (enclosed_real inx.1.2.2.2).1
  have floor := (five_group_floor (d+3) (by omega) v vp ord mass X.base inx.1 X.f1 fu).2.2
  change ∀i : Fin 3,realUnit (fiveFloor (d+3) X.base X.f1)≤residualBin w i at floor
  have mono (i : Fin (r+2)) : w i.succ≤residualBin w ⟨i.val%3,Nat.mod_lt _ (by decide)⟩ := by
    have h := single_le_sum (s:=univ) (f:=fun j : Fin (r+2)=>if j.val%3=i.val%3 then w j.succ else 0)
      (fun j _=>ite_nonneg (show 0≤w j.succ from (vp _).le) le_rfl) (mem_univ i)
    simpa only [if_pos rfl] using h
  fin_cases k
  · change realUnit (max X.base.j0 (fiveFloor (d+3) X.base X.f1))≤residualBin w 0
    rw [realUnit_max]
    exact max_le (jl.trans (mono 0)) (floor 0)
  · change realUnit (max X.f0 (fiveFloor (d+3) X.base X.f1))≤residualBin w 1
    rw [realUnit_max]
    exact max_le (fl.trans (mono 1)) (floor 1)
  · exact floor 2

theorem basic_fixed_leaf {r d : ℕ} (d1 : 1≤d) (size : r≤d)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (X : FiveBox) (dom : boxDomain X.base) (inx : fiveInside X (spectralPoint v) (spectralTail v 2))
    (den : 0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(fiveMoments d X.base X.f0).lower))
    (core : Matrix (Fin 3) (Fin 3) ℤ)
    (chk : FiveSpectral.coreCheckCorner (coreBox X) core (fun i=>FiveSpectral.q (basicCornerLoads d X i)) (waterBudget d X)=true)
    (miss : waterBudget d X≤X.base.b0+(bounds X.base).miss) : 7/9+2/(9*((d+3:ℕ):ℝ))<rho v 2 := by
  have b := water_budget_bound d1 size v vp ord mass X dom inx den
  have x' := cyclic_integer_payoff v vp ord mass X inx _ _ core chk (basic_corner_loads_sound size v vp ord mass X inx) miss
  apply (lt_div_iff₀ (universal_y_positive (by omega : 2<2+(r+3)) v vp)).mpr
  linarith only [b,x']

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
