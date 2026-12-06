import VolumePaper.PairEndDirectBoxTilts
import VolumePaper.PairEndDirectBoxSymmetric
import VolumePaper.PairEndDirectBoxDeterminant
import VolumePaper.PairEndDirectAffine
import VolumePaper.PairEndDirectPointMerits

namespace VolumePaper.PairEnd.DirectCover
open VolumePaper.PairEnd
noncomputable section

theorem grouped_box_witness (B : Box) (p : Point) (domain : boxDomain B) (insideB : inside B p)
    (f : feasible p) (hp : 0<p.h) (X u : ℝ) (phy : PhysicalLowerMerits p X u) (k K : ℤ)
    (g : ℤ)
    (geq : g=max 0 ((S-B.a1-2*B.j1)/3))
    (cubic : cubicPass B k g=true) (same : K≤B.b0+(bounds B).miss)
    (arm : (K≤S+md (max 0 (B.b0-B.a1)) (rd (S+k-g) (B.b0+(S+k-g))+rd g (B.b0+g))) ∨
      (let eta1 := S+updiv (S+2*B.a1) 3
       mu B.h1 (max 0 (eta1+2*B.a1-B.b0))≤B.b0 ∧
       detEnd B g (S+k) K=true ∧ detEnd B g eta1 K=true)) :
    realUnit K≤X := by
  let e := S+updiv (S+2*B.a1) 3
  have bp := (realUnit_pos (lt_of_lt_of_le (by decide) domain.1)).trans_le (enclosed_real insideB.1).1
  have Ap := (fixed_lower_nil domain.2.2.2.2.1).trans (enclosed_real insideB.2.2.1).1
  have Jp := (fixed_lower_nil domain.2.2.2.2.2.2.1).trans (enclosed_real insideB.2.2.2).1
  have gL := rounded_group_floor B p insideB
  rw [←geq] at gL
  obtain ⟨gp,gU⟩ := gL
  obtain ⟨Y,z,mass,Yrange,zlo,zup,zpoly,sym,det⟩ := phy.grouped _ gp gU
  have kz := cubic_witness_sound B p insideB domain g k gp Y z mass Yrange zlo zpoly cubic
  have kpos : 0≤realUnit k := by
    dsimp [cubicPass] at cubic
    exact fixed_lower_nil ((show 0≤S/3 by decide).trans (of_decide_eq_true cubic).1)
  have g1 : realUnit g≤1 := gU.trans (max_le (by norm_num) (by linarith))
  have miss := realUnit_mono same
  rw [realUnit_add] at miss
  have mx := miss.trans (add_le_add (enclosed_real insideB.1).1 (box_missing_mass B p insideB f))
  rcases arm with s|⟨guard,low,high⟩
  · apply (le_min mx _).trans sym
    exact (realUnit_mono s).trans (symmetric_box_merit B p domain insideB f k g (1+z) kpos gp g1 (by linarith))
  · have upper := rounded_divisor_upper (S+2*B.a1) (y:=3) (by decide)
    simp at upper
    have eh : 1+z≤realUnit e := by
      rw [show realUnit e=1+realUnit (updiv (S+2*B.a1) 3) by simp [e]]
      linarith only [upper,zup,(enclosed_real insideB.2.2.1).2]
    have el : realUnit (S+k)≤1+z := by simp;linarith only [kz]
    have gg : realUnit g≤realUnit (S+k) := by simp;linarith only [g1,kpos]
    have trueguard : 1+z≤p.b/p.h+p.b-2*p.a := by
      have H := (rounded_product_upper B.h1 (max 0 (e+2*B.a1-B.b0))).trans (realUnit_mono guard)
      simp at H
      have U := (enclosed_real insideB.2.1).2
      have A := (enclosed_real insideB.2.2.1).2
      have b := (enclosed_real insideB.1).1
      have t : 1+z+2*p.a-p.b≤max 0 (realUnit e+2*realUnit B.a1-realUnit B.b0) :=
        (by linarith only [eh,A,b] : 1+z+2*p.a-p.b≤realUnit e+2*realUnit B.a1-realUnit B.b0).trans (le_max_right _ _)
      have k := (mul_le_mul_of_nonneg_left t hp.le).trans
        ((mul_le_mul_of_nonneg_right U (le_max_left _ _)).trans (H.trans b))
      have q : 1+z+2*p.a-p.b≤p.b/p.h := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using k)
      linarith only [q]
    apply (le_min mx _).trans (det trueguard)
    exact determinant_endpoint_interpolation p.b p.h p.a (realUnit g) (realUnit (S+k)) (realUnit e) (1+z)
      (realUnit K) bp hp.le gp gg el eh (det_endpoint_signed B p domain insideB f hp.le g (S+k) K gp gg low)
      (det_endpoint_signed B p domain insideB f hp.le g e K gp (gg.trans (el.trans eh)) high)

end
end VolumePaper.PairEnd.DirectCover
