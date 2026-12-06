import VolumePaper.PairEndFiniteFiveFloors

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset
noncomputable section

def residualBin {r : ℕ} (w : Fin (r+3)→ℝ) (i : Fin 3) : ℝ :=
  ∑j : Fin (r+2),if j.val%3=i.val then w j.succ else 0

theorem small_cyclic_loads {r : ℕ} (size : r≤4) (w : Fin (r+3)→ℝ) (wp : ∀j,0≤w j)
    (ord : Antitone w) (mass : ∑j,w j=1) :
    let A := w 0
    let J := w 1
    let F := w 2
    let R := 1-A-J-F
    let t := residualBin w
    0≤R ∧ J≤t 0 ∧ (1-A)/3≤t 0 ∧ J+(R-F)/3≤t 0 ∧
    F≤t 1 ∧ (1-A-J)/3≤t 1 ∧ F+(R-2*F)/3≤t 1 ∧
    R/3≤t 2 ∧ (r≤1 → R≤t 2) := by
  interval_cases r
  · have o0 := ord (show (0:Fin 3)≤1 by decide)
    have o1 := ord (show (1:Fin 3)≤2 by decide)
    have p0 := wp (0:Fin 3)
    have p1 := wp (1:Fin 3)
    have p2 := wp (2:Fin 3)
    norm_num [residualBin,Fin.sum_univ_succ] at mass ⊢
    repeat' constructor
    all_goals first | linarith | (intro h;omega)
  · have o0 := ord (show (0:Fin 4)≤1 by decide)
    have o1 := ord (show (1:Fin 4)≤2 by decide)
    have o2 := ord (show (2:Fin 4)≤3 by decide)
    have p0 := wp (0:Fin 4)
    have p1 := wp (1:Fin 4)
    have p2 := wp (2:Fin 4)
    have p3 := wp (3:Fin 4)
    norm_num [residualBin,Fin.sum_univ_succ] at mass ⊢
    simp only [show w ((2:Fin 3).succ)=w 3 by rfl] at mass ⊢
    repeat' constructor
    all_goals first | linarith | (intro h;omega)
  · have o0 := ord (show (0:Fin 5)≤1 by decide)
    have o1 := ord (show (1:Fin 5)≤2 by decide)
    have o2 := ord (show (2:Fin 5)≤3 by decide)
    have o3 := ord (show (3:Fin 5)≤4 by decide)
    have p0 := wp (0:Fin 5)
    have p1 := wp (1:Fin 5)
    have p2 := wp (2:Fin 5)
    have p3 := wp (3:Fin 5)
    have p4 := wp (4:Fin 5)
    norm_num [residualBin,Fin.sum_univ_succ] at mass ⊢
    simp only [show w ((2:Fin 4).succ)=w 3 by rfl,
      show w ((2:Fin 3).succ.succ)=w 4 by rfl] at mass ⊢
    repeat' constructor
    all_goals first | linarith | (intro h;omega)
  · have o0 := ord (show (0:Fin 6)≤1 by decide)
    have o1 := ord (show (1:Fin 6)≤2 by decide)
    have o2 := ord (show (2:Fin 6)≤3 by decide)
    have o3 := ord (show (3:Fin 6)≤4 by decide)
    have o4 := ord (show (4:Fin 6)≤5 by decide)
    have p0 := wp (0:Fin 6)
    have p1 := wp (1:Fin 6)
    have p2 := wp (2:Fin 6)
    have p3 := wp (3:Fin 6)
    have p4 := wp (4:Fin 6)
    have p5 := wp (5:Fin 6)
    norm_num [residualBin,Fin.sum_univ_succ] at mass ⊢
    simp only [show w ((2:Fin 5).succ)=w 3 by rfl,
      show w ((2:Fin 4).succ.succ)=w 4 by rfl,
      show w ((2:Fin 3).succ.succ.succ)=w 5 by rfl] at mass ⊢
    repeat' constructor
    all_goals first | linarith | (intro h;omega)
  · have o0 := ord (show (0:Fin 7)≤1 by decide)
    have o1 := ord (show (1:Fin 7)≤2 by decide)
    have o2 := ord (show (2:Fin 7)≤3 by decide)
    have o3 := ord (show (3:Fin 7)≤4 by decide)
    have o4 := ord (show (4:Fin 7)≤5 by decide)
    have o5 := ord (show (5:Fin 7)≤6 by decide)
    have p0 := wp (0:Fin 7)
    have p1 := wp (1:Fin 7)
    have p2 := wp (2:Fin 7)
    have p3 := wp (3:Fin 7)
    have p4 := wp (4:Fin 7)
    have p5 := wp (5:Fin 7)
    have p6 := wp (6:Fin 7)
    norm_num [residualBin,Fin.sum_univ_succ] at mass ⊢
    simp only [show w ((2:Fin 6).succ)=w 3 by rfl,
      show w ((2:Fin 5).succ.succ)=w 4 by rfl,
      show w ((2:Fin 4).succ.succ.succ)=w 5 by rfl,
      show w ((2:Fin 3).succ.succ.succ.succ)=w 6 by rfl] at mass ⊢
    repeat' constructor
    all_goals first | linarith | (intro h;omega)

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
