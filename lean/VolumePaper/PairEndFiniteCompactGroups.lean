import VolumePaper.PairEndFiniteCompactCubic
import VolumePaper.PairEndDirectBoxGroups
import VolumePaper.PairEndDirectPointPhysical

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem finite_grouped_box {m : ℕ} (N : ℕ) (np : 0<N) (size : m+2≤N)
    (round : roundedTailCount (m+2)≤N) (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (total : ∑i,spectralTail v i=1) (B : Box)
    (domain : boxDomain B) (insideB : inside B (spectralPoint v))
    (f : feasible (spectralPoint v)) (hp : 0<(spectralPoint v).h) (k K g : ℤ)
    (geq : g=binFloor N B) (cube : cubic N B k g=true) (same : K≤B.b0+(bounds B).miss)
    (arm : (K≤S+md (max 0 (B.b0-B.a1)) (rd (S+k-g) (B.b0+(S+k-g))+rd g (B.b0+g))) ∨
      (let eta1 := S+updiv (S+2*B.a1) 3
       mu B.h1 (max 0 (eta1+2*B.a1-B.b0))≤B.b0 ∧
       detEnd B g (S+k) K=true ∧ detEnd B g eta1 K=true)) :
    realUnit K≤x v 2 := by
  let p := spectralPoint v
  let X := x v 2
  let e := S+updiv (S+2*B.a1) 3
  have bp := (realUnit_pos (lt_of_lt_of_le (by decide) domain.1)).trans_le (enclosed_real insideB.1).1
  have Ap := (fixed_lower_nil domain.2.2.2.2.1).trans (enclosed_real insideB.2.2.1).1
  have Jp := (fixed_lower_nil domain.2.2.2.2.2.2.1).trans (enclosed_real insideB.2.2.2).1
  have gL := finite_group_floor N B p insideB
  rw [←geq] at gL
  obtain ⟨gp,gU⟩ := gL
  have BA : p.j≤p.a := ord (by change 2+0≤2+1;decide)
  have tailB (j : Fin (m+1)) : v (j.succ.natAdd 2)≤p.j := ord (by change 2+1≤2+(j.val+1);omega)
  have pb : m+1≤3*((N+1)/3) := by omega
  obtain ⟨Y,z,mass,Yrange,zlo,zup,zpoly,sym,det⟩ := finite_compact_group_merits v vp ord total ((N+1)/3) pb p.j
    (realUnit g) Jp tailB BA gp gU
  have nR : (0:ℝ)<roundedTailCount (m+2) := by exact_mod_cast (show 0<roundedTailCount (m+2) by unfold roundedTailCount;omega)
  have nr : (roundedTailCount (m+2):ℝ)≤N := by exact_mod_cast round
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
    (show 0<3*(roundedTailCount (m+2):ℝ) by positivity) (mul_le_mul_of_nonneg_left nr (by norm_num : (0:ℝ)≤3))
  have kz := finite_cubic_sound N np B p insideB domain g k gp Y z mass Yrange (by linarith only [zlo,small]) zpoly cube
  have kpos : 0≤realUnit k := fixed_lower_nil ((show 0≤S/3 by decide).trans (of_decide_eq_true cube).1)
  have g1 : realUnit g≤1 := gU.trans (max_le (max_le (by norm_num) (by linarith only [Ap,Jp])) (by
    have n : 0≤(((N+1)/3:ℕ):ℝ)*p.j := mul_nonneg (by positivity) Jp
    linarith only [n,Ap]))
  change min (p.b+(∑i : Fin (m+2),if 2 ≤ i.val then spectralTail v i else 0)) (1+symmetricMerit p.b p.a (realUnit g) (1+z))≤X at sym
  change 1+z≤v ((0:Fin 2).castAdd (m+2))+p.b-2*p.a →
    min (p.b+(∑i : Fin (m+2),if 2 ≤ i.val then spectralTail v i else 0)) (1+determinantMerit p.b p.h p.a (realUnit g) (1+z))≤X at det
  rw [tail_remainder _ total] at sym det
  have ab : p.b/p.h=v ((0:Fin 2).castAdd (m+2)) := by
    dsimp [p,spectralPoint];field_simp [(vp _).ne']
  have dt : 1+z≤p.b/p.h+p.b-2*p.a →
      min (p.b+(1-p.a-p.j)) (1+determinantMerit p.b p.h p.a (realUnit g) (1+z))≤X := by
    intro h
    apply det
    rw [←ab];exact h
  change z≤(1+2*p.a)/3 at zup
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
    apply (le_min mx _).trans (dt trueguard)
    exact determinant_endpoint_interpolation p.b p.h p.a (realUnit g) (realUnit (S+k)) (realUnit e) (1+z)
      (realUnit K) bp hp.le gp gg el eh (det_endpoint_signed B p domain insideB f hp.le g (S+k) K gp gg low)
      (det_endpoint_signed B p domain insideB f hp.le g e K gp (gg.trans (el.trans eh)) high)

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

