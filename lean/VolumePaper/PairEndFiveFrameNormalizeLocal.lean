import VolumePaper.PairEndFiveFrameLocal

namespace VolumePaper.PairEnd.FiveFrameLocal
open Finset
open scoped BigOperators Classical
noncomputable section

def FacesStrict : Prop :=
  ∀ (j : Fin 6) (s : ℝ), (s=1 ∨ s= -1) → ∀ y : Fin 8→ℝ, (∀i,|y i|≤1) → 0<y 0 →
    2*(centerParam y)^4+(centerParam y)^2=2 → ∃e,0<merit (centerParam y) (point j s y) e

theorem canonical_strict_of_faces (faces : FacesStrict) {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2)
    (x : Fin 6→ℝ) (near : ∀i,|x i-center a i|≤1/200) (ne : x≠center a) :
    ∃e,0<merit a x e := by
  let d (i : Fin 6) := x i-center a i
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image (univ : Finset (Fin 6)) (fun i => |d i|) univ_nonempty
  let δ := |d j|
  have each (i : Fin 6) : |d i|≤δ := maximal i (mem_univ _)
  have dp : 0<δ := by
    by_contra! h
    apply ne
    funext i
    have z : d i=0 := abs_nonpos_iff.mp ((each i).trans h)
    exact sub_eq_zero.mp z
  let q := 200*δ
  let z := (1000000*a-883616)/10
  let u (i : Fin 6) := d i/δ
  let y (i : Fin 8) : ℝ := Fin.addCases (m:=2) (n:=6) (motive:=fun _ => ℝ) (![q,z] : Fin 2→ℝ) u i
  have y0 : y 0=q := rfl
  have y1 : y 1=z := rfl
  have yu (i : Fin 6) : y (i.natAdd 2)=u i := Fin.addCases_right i
  have qa : |q|≤1 := by
    rw [abs_of_nonneg (show 0≤q by dsimp [q]; positivity)]
    dsimp [q,δ]; linarith only [near j]
  have zr := center_range ap eq
  have za : |z|≤1 := abs_le.mpr ⟨by dsimp [z];linarith only [zr.1],by dsimp [z];linarith only [zr.2]⟩
  have ua i : |u i|≤1 := by
    rw [show u i=d i/δ by rfl,abs_div,abs_of_pos dp,div_le_iff₀ dp,one_mul];exact each i
  have unit (i : Fin 8) : |y i|≤1 := by
    refine Fin.addCases (m:=2) (n:=6) (fun k => ?_) (fun k => ?_) i
    · fin_cases k <;> first | exact qa | exact za
    · simpa only [yu] using ua k
  have ya : centerParam y=a := by rw [centerParam,y1];dsimp [z];ring
  have uj : u j=1 ∨ u j= -1 := by
    rcases le_or_gt 0 (d j) with h|h
    · left; have e : δ=d j := abs_of_nonneg h
      exact (div_eq_iff dp.ne').2 (by rw [one_mul,e])
    · right; have e : δ= -(d j) := abs_of_neg h
      exact (div_eq_iff dp.ne').2 (by rw [e];ring)
  have phys : point j (u j) y=x := by
    funext i
    rw [point,ya,y0,yu]
    have c : (if i=j then u j else u i)=u i := by split_ifs with h <;> simp [h]
    rw [c]
    dsimp [u,q,d]
    field_simp [dp.ne'] <;> ring
  have improve := faces j (u j) uj y unit (by rw [y0];dsimp [q];positivity) (by rw [ya];exact eq)
  rwa [ya,phys] at improve

theorem canonical_weak_of_faces (faces : FacesStrict) {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2)
    (x : Fin 6→ℝ) (near : ∀i,|x i-center a i|≤1/200) :
    ∃e,0<w x e ∧ (2-a^2)/8*denominator x e≤w x e := by
  by_cases atCenter : x=center a
  · subst x
    refine ⟨0,by norm_num [w_chart,chartWeights],?_⟩
    exact sub_nonneg.mp (center_merit eq 0 (by decide) (by decide)).ge
  obtain ⟨e,pos⟩ := canonical_strict_of_faces faces ap eq x near atCenter
  have r := center_range ap eq
  have sq := pow_le_pow_left₀ ap.le r.2 2
  have tau : 0≤(2-a^2)/8 := by nlinarith only [sq]
  have W e : 0≤w x e := sq_nonneg _
  have D : 0≤denominator x e := by
    apply add_nonneg (mul_nonneg (by norm_num) (W e))
    exact sum_nonneg (fun f _ => by split_ifs <;> first | exact W f | exact le_rfl)
  exact ⟨e,(mul_nonneg tau D).trans_lt (sub_pos.mp pos),(sub_pos.mp pos).le⟩

end
end VolumePaper.PairEnd.FiveFrameLocal
