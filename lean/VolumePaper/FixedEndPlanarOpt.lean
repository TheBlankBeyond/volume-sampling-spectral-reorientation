import VolumePaper.FixedEndGame
import Mathlib.LinearAlgebra.Matrix.Notation

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

def planarMoment {m : ℕ} (W : RMat m 2) (q : Fin m → ℝ) : Square 2 :=
  ∑ i, q i • vecMulVec (W i) (W i)

def planarMixed (A B : Square 2) : ℝ :=
  A 0 0*B 1 1+B 0 0*A 1 1-A 0 1*B 1 0-B 0 1*A 1 0

theorem det_planar_affine (A B : Square 2) (t : ℝ) :
    (A+t • B).det=A.det+t*planarMixed A B+t^2*B.det := by
  simp only [det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,planarMixed]
  ring

theorem det_planar_rank_one (v : Fin 2 → ℝ) : (vecMulVec v v).det=0 := by
  simp [det_fin_two,vecMulVec_apply]
  ring

theorem planarMoment_pos {m : ℕ} (W : RMat m 2) (q : Fin m → ℝ) (hq : ∀ i,0≤q i) :
    (planarMoment W q).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => (rankOne_posSemidef (W i)).smul (hq i))

/-- A determinant-maximizing covariance in the finite support hull has
trace at most twice its determinant whenever identity is feasible. This
follows by differentiating the determinant along its segment to identity. -/
theorem optimal_planar_covariance {m : ℕ} (W : RMat m 2) (p : Fin m → ℝ)
    (hp : ∀ i, 0≤p i) (hm : ∑ i,p i=1) (hi : planarMoment W p=1) :
    ∃ q : Fin m → ℝ, (∀ i,0≤q i) ∧ (∑ i,q i)=1 ∧
      (∀ z : Fin m → ℝ, (∀ i,0≤z i) → (∑ i,z i)=1 → (planarMoment W z).det≤(planarMoment W q).det) ∧
      (planarMoment W q).PosDef ∧ (planarMoment W q).trace≤2*(planarMoment W q).det := by
  let S : Set (Fin m → ℝ) := Set.Icc 0 1 ∩ {q | ∑ i,q i=1}
  have comp : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have mem (z : Fin m → ℝ) (hn : ∀ i,0≤z i) (hz : ∑ i,z i=1) : z∈S :=
    ⟨⟨hn,fun i => (single_le_sum (s := univ) (fun j _ => hn j) (mem_univ i)).trans_eq hz⟩,hz⟩
  have con : Continuous (fun z => (planarMoment W z).det) := by
    unfold planarMoment
    fun_prop
  obtain ⟨q,hq,hmax⟩ := comp.exists_isMaxOn ⟨p,mem p hp hm⟩ con.continuousOn
  let J := planarMoment W q
  have qm : ∑ i,q i=1 := hq.2
  have qn (i) : 0≤q i := hq.1.1 i
  have hge : 1≤J.det := by simpa [hi,J] using hmax (mem p hp hm)
  have hd : J.PosDef := (planarMoment_pos W q qn).posDef_iff_det_ne_zero.mpr (by linarith)
  refine ⟨q,qn,qm,fun z hn hz => hmax (mem z hn hz),hd,?_⟩
  have slope (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
      J.trace-2*J.det+t*(J.det-J.trace+1)≤0 := by
    let z := fun i => (1-t)*q i+t*p i
    have hzn i : 0≤z i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (qn i)) (mul_nonneg ht.le (hp i))
    have hzm : ∑ i,z i=1 := by simp only [z,sum_add_distrib,←mul_sum,qm,hm]; ring
    have hz : planarMoment W z=(1-t) • J+t • (1 : Square 2) := by
      rw [←hi]
      simp only [J,planarMoment,z,add_smul,mul_smul,sum_add_distrib,Finset.smul_sum]
    have h := hmax (mem z hzn hzm)
    change (planarMoment W z).det≤J.det at h
    rw [hz] at h
    have compare : ((1-t) • J+t • (1 : Square 2)).det-J.det=
        t*(J.trace-2*J.det+t*(J.det-J.trace+1)) := by
      simp only [det_fin_two,trace_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.one_apply,Fin.zero_ne_one,(show (1:Fin 2)≠0 by decide),if_true,if_false,mul_zero,mul_one]
      ring
    have neg := sub_nonpos.mpr h
    rw [compare] at neg
    exact nonpos_of_mul_nonpos_right neg ht
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => J.trace-2*J.det+t n*(J.det-J.trace+1)) atTop (𝓝 (J.trace-2*J.det)) := by
    simpa using (tendsto_const_nhds (x := J.trace-2*J.det)).add (ht0.mul_const (J.det-J.trace+1))
  apply sub_nonpos.mp
  apply le_of_tendsto' hlim
  intro n
  apply slope
  · dsimp [t]; positivity
  · dsimp [t]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) n]

end
end VolumePaper.FixedEnd
