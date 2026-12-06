import VolumePaper.PairEndFiniteFiveGroupMerits
import VolumePaper.PairEndFiniteCompactCubic
import VolumePaper.PairEndFiniteCompactSorted

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

def fiveFloor (N : ℕ) (B : Box) (f : ℤ) : ℤ :=
  max (max (binFloor N B) ((S-B.a1-B.j1-f)/3)) (S-B.a1-B.j1-(2*(((N+1)/3:ℕ):ℤ)-1)*f)

theorem five_group_floor {r : ℕ} (N : ℕ) (size : r+3≤N)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (insideB : inside B (spectralPoint v)) (f : ℤ) (fhi : spectralTail v 2≤realUnit f) :
    let g := realUnit (fiveFloor N B f)
    0≤g ∧ g≤1 ∧ ∀i : Fin 3,g≤∑j : Fin (r+2),if j.val%3=i.val then v (j.succ.natAdd 2) else 0 := by
  let p := (N+1)/3
  let w := spectralTail v
  let t := fun j : Fin (r+2) => w j.succ
  have size' : r+2≤3*p := by dsimp [p];omega
  have pp : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by dsimp [p];omega)
  have wo : Antitone w := fun _ _ h => ord (Nat.add_le_add_left h _)
  have to' : Antitone t := fun i j h => wo (Fin.succ_le_succ_iff.mpr h)
  have jt (i : Fin (r+2)) : t i≤w 1 := wo (by change (1:ℕ) ≤ i.val+1;omega)
  have m : w 0+∑j,t j=1 := by simpa only [Fin.sum_univ_succ] using mass
  have old := finite_bin_ranges size' t (fun _ => (vp _).le) to' (w 0) (w 1) (vp _).le jt m
  have basic := finite_group_floor N B (spectralPoint v) insideB
  have af : w 0≤realUnit B.a1 := (enclosed_real insideB.2.2.1).2
  have jf : w 1≤realUnit B.j1 := (enclosed_real insideB.2.2.2).2
  have br := rounded_divisor_lower (S-B.a1-B.j1-f) (y:=3) (by decide)
  simp only [realUnit_sub,realUnit_scale,Nat.cast_ofNat] at br
  have H (i : Fin 3) : realUnit (fiveFloor N B f)≤∑j,if j.val%3=i.val then t j else 0 := by
    have z := third_tail_bin_floors size' w (fun _ => (vp _).le) wo mass i
    dsimp only [cyclicTailLoads] at z
    simp only [add_sub_cancel_left] at z
    dsimp only [fiveFloor,realUnit_max]
    rw [realUnit_max,realUnit_max]
    refine max_le (max_le (basic.2.trans (old i).1) ?_) ?_
    · apply br.trans
      linarith only [z.1,af,jf,fhi]
    · simp only [realUnit_sub,realUnit_scale,unit_int_multiple,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
      have pc : 0≤2*(p:ℝ)-1 := by linarith only [pp]
      change 1-realUnit B.a1-realUnit B.j1-(2*(p:ℝ)-1)*realUnit f≤_
      nlinarith only [z.2,af,jf,mul_le_mul_of_nonneg_left fhi pc]
  have g0 : 0≤realUnit (fiveFloor N B f) := by
    simp only [fiveFloor,realUnit_max]
    exact (basic.1.trans (le_max_left _ _)).trans (le_max_left _ _)
  have cap : (∑j : Fin (r+2),if j.val%3=(0:Fin 3).val then t j else 0)≤∑j,t j := by
    apply sum_le_sum;intro i _;split <;> first | exact le_rfl | exact (vp _).le
  have w0 : 0≤w 0 := (vp _).le
  exact ⟨g0,(H 0).trans (cap.trans (by linarith only [m,w0])),H⟩

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
