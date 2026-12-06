import VolumePaper.PairEndFiniteFixedCyclicCorner
import VolumePaper.PairEndFiniteSmallCyclic

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

def cornerLoads (N : ℕ) (X : FiveBox) : Fin 3→ℤ :=
  let B := X.base
  let f := X.f1
  let r := max 0 (S-B.a1-B.j1-f)
  let g := fiveFloor N B f
  ![max (max (max B.j0 ((S-B.a1)/3)) (B.j0+(r-f)/3)) g,
    max (max (max X.f0 ((S-B.a1-B.j1)/3)) (X.f0+(r-2*f)/3)) g,
    max g (if N=4 then r else r/3)]

theorem corner_loads_sound {r d : ℕ} (size : r≤d) (d4 : d≤4)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (X : FiveBox) (inx : fiveInside X (spectralPoint v) (spectralTail v 2)) (i : Fin 3) :
    realUnit (cornerLoads (d+3) X i) ≤ residualBin (spectralTail v) i := by
  let w := spectralTail v
  let B := X.base
  let Q := max 0 (S-B.a1-B.j1-X.f1)
  obtain ⟨ib,ff⟩ := inx
  obtain ⟨al,au⟩ := enclosed_real ib.2.2.1
  obtain ⟨jl,ju⟩ := enclosed_real ib.2.2.2
  obtain ⟨fl,fu⟩ := enclosed_real ff
  change w 0≤realUnit B.a1 at au
  change realUnit B.j0≤w 1 at jl
  change w 1≤realUnit B.j1 at ju
  change w 2≤realUnit X.f1 at fu
  change realUnit X.f0≤w 2 at fl
  have wo : Antitone w := fun _ _ h => ord (Nat.add_le_add_left h _)
  obtain ⟨rp,j0,j1,j2,f0,f1,f2,f3,single⟩ := small_cyclic_loads (size.trans d4) w (fun _ => (vp _).le) wo mass
  have gf := (five_group_floor (d+3) (by omega) v vp ord mass B ib X.f1 fu).2.2
  have Qcap : realUnit Q≤1-w 0-w 1-w 2 := by
    simp only [Q,realUnit_max,realUnit_zero,realUnit_sub,realUnit_scale]
    exact max_le rp (by linarith only [au,ju,fu])
  have lowJ := rounded_divisor_lower (S-B.a1) (y:=3) (by decide)
  have lowF := rounded_divisor_lower (S-B.a1-B.j1) (y:=3) (by decide)
  have plusJ := rounded_divisor_lower (Q-X.f1) (y:=3) (by decide)
  have plusF := rounded_divisor_lower (Q-2*X.f1) (y:=3) (by decide)
  have third := rounded_divisor_lower Q (y:=3) (by decide)
  simp only [realUnit_sub,realUnit_scale,unit_int_multiple,Int.cast_ofNat,Nat.cast_ofNat] at lowJ lowF plusJ plusF third
  change ∀i : Fin 3,realUnit (fiveFloor (d+3) B X.f1)≤residualBin w i at gf
  fin_cases i
  · change realUnit (max (max (max B.j0 ((S-B.a1)/3)) (B.j0+(Q-X.f1)/3)) _)≤residualBin w 0
    simp only [realUnit_max,realUnit_add]
    exact max_le (max_le (max_le (jl.trans j0) (by linarith only [lowJ,j1,au])) (by linarith only [plusJ,j2,jl,Qcap,fu])) (gf 0)
  · change realUnit (max (max (max X.f0 ((S-B.a1-B.j1)/3)) (X.f0+(Q-2*X.f1)/3)) _)≤residualBin w 1
    simp only [realUnit_max,realUnit_add]
    exact max_le (max_le (max_le (fl.trans f0) (by linarith only [lowF,f1,au,ju])) (by linarith only [plusF,f2,fl,Qcap,fu])) (gf 1)
  · change realUnit (max _ (if d+3=4 then Q else Q/3))≤residualBin w 2
    rw [realUnit_max]
    apply max_le (gf 2)
    split
    · exact Qcap.trans (single (by omega))
    · exact third.trans (by linarith only [Qcap,f3])

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
