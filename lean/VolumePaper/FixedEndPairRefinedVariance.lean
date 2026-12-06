import VolumePaper.FixedEndPairInverseFrameBridge
import VolumePaper.FixedEndPairFrameLeverages

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar VolumePaper.Model Finset Real
open scoped Real BigOperators
noncomputable section

/-- At the forty-five-row cutoff the exact balanced quadratic gives
a uniform deficit with leading constant 0.46. -/
theorem refined_balanced_deficit {n : ℕ} (hn : 45≤n) :
    (4/3-balancedFrameRoot n)*(n:ℝ)^2≤46/100 := by
  let N : ℝ := n
  let p := (singletonCount n:ℝ)/N
  let h := (doubleCount n:ℝ)/N
  let x := PairEnd.occupancyRoot h p
  have N45 : 45≤N := by dsimp [N]; exact_mod_cast hn
  have np : 0<N := by linarith
  obtain ⟨cp,ch,m,_,_,_,_⟩ := balanced_counts n (by omega)
  have hp : 0<h := div_pos (Nat.cast_pos.mpr ch) np
  have pp : 0<p := div_pos (Nat.cast_pos.mpr cp) np
  have m' : 2*h+p=1 := by dsimp [p,h]; field_simp [np.ne']; dsimp [N]; exact_mod_cast (show 2*doubleCount n+singletonCount n=n by omega)
  obtain ⟨eq,xlow,_⟩ := occupancy_root_deficit hp pp m'
  change (1/3-x)*(1/3+x+p)=(p-1/3)^2 at eq
  change 0≤1/3-x at xlow
  have raw : 1/3-x≤4/(3*N^2) := (balanced_frame_deficit (show 4≤n by omega)).2
  have cs : |p-1/3|≤2/(3*N) := (count_frequency_bound n (by omega)).1
  have N2 : 45^2≤N^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr N45) (show 0≤N+45 by linarith)]
  have pl : 2/(3*N)≤2/135 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have xl : 4/(3*N^2)≤4/(3*45^2) := (div_le_iff₀ (by positivity)).2 (by linarith only [N2])
  have lower : 49/50≤1/3+x+p := by linarith only [(abs_le.mp cs).1,pl,raw,xl]
  have sq := sq_le_sq' (neg_le_of_abs_le cs) (le_of_abs_le cs)
  have hb : (1/3-x)*(49/50)≤(2/(3*N))^2 :=
    (mul_le_mul_of_nonneg_left lower xlow).trans (eq.le.trans sq)
  have zn := mul_le_mul_of_nonneg_right hb (sq_nonneg N)
  have cancel : (2/(3*N))^2*N^2=4/9 := by field_simp [np.ne']; ring
  rw [cancel] at zn
  change (4/3-(1+x))*N^2≤46/100
  nlinarith only [zn]

/-- Physical variance and pairwise leverage margins for every competitive
frame in dimension at least 45. The distinct-row product and reciprocal
bounds exploit the sum of both row deviations. -/
theorem refined_variance_pairs {n : ℕ} (hn : 45≤n) (U : RMat n 2) (hU : Parseval U)
    (G : ℝ) (low : balancedFrameRoot n≤G) (upper : (n:ℝ)*G≤basisCost U) :
    let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
    (1333/1000≤G) ∧ ((∑i,(t i-1)^2)*(n:ℝ)≤104/100) ∧
    (∀i,847/1000≤t i ∧ t i≤1153/1000) ∧
    (∀i j,i≠j → 1/t i+1/t j≤2244/1000 ∧ 596/1000≤(t i*t j)^2) := by
  let N : ℝ := n
  let t i := N*lev (U · 0) (U · 1) i/2
  let E := ∑i,(t i-1)^2
  have N45 : 45≤N := by dsimp [N]; exact_mod_cast hn
  have Np : 0<N := by linarith
  have N2 : 45^2≤N^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr N45) (show 0≤N+45 by linarith)]
  have deficit : (4/3-G)*N^2≤46/100 := (mul_le_mul_of_nonneg_right (sub_le_sub_left low _) (sq_nonneg N)).trans (refined_balanced_deficit hn)
  have Gp : 1333/1000≤G := by
    by_contra! bad
    nlinarith only [deficit,mul_pos (sub_pos.mpr bad) (sq_pos_of_pos Np),N2]
  have V := frame_leverage_variance (n:=n) (by omega) (U · 0) (U · 1)
    (by simpa using PairSharp.gram_entries hU 0 0) (by simpa using PairSharp.gram_entries hU 1 1)
    (by simpa using PairSharp.gram_entries hU 0 1) G (by linarith only [Gp]) (frame_pair_polynomial U G upper)
  change 4*(G-1)*E≤N*(4-3*G) at V
  have Ep : 0≤E := sum_nonneg (fun _ _ => sq_nonneg _)
  have EN : E*N≤104/100 := by
    nlinarith only [mul_le_mul_of_nonneg_right V Np.le,deficit,mul_nonneg (sub_nonneg.mpr Gp) (mul_nonneg Ep Np.le)]
  have Eb : E≤104/(100*45) := by nlinarith only [EN,mul_le_mul_of_nonneg_left N45 Ep]
  have oneSq i : (t i-1)^2≤E := single_le_sum (f:=fun i => (t i-1)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have range i : 847/1000≤t i ∧ t i≤1153/1000 := by
    have v : (t i-1)^2≤(153/1000)^2 := (oneSq i).trans (Eb.trans (by norm_num))
    have h := (sq_le_sq).mp v
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤153/1000)] at h
    exact ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  refine ⟨Gp,EN,range,?_⟩
  intro i j ij
  have both : (t i-1)^2+(t j-1)^2≤E := by
    rw [←Finset.sum_pair ij (f:=fun i => (t i-1)^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  let a := t i-1
  let b := t j-1
  change a^2+b^2≤E at both
  have sums : -(216/1000)≤a+b := by
    have sq : (a+b)^2≤(216/1000)^2 := by nlinarith only [sq_nonneg (a-b),both,Eb]
    have h := (sq_le_sq).mp sq
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤216/1000)] at h
    exact (abs_le.mp h).1
  have term (v : ℝ) (lo : 847/1000≤v) : 1/v≤1-(v-1)+(v-1)^2/(847/1000) := by
    have vp : 0<v := by linarith
    have eq : 1/v=1-(v-1)+(v-1)^2/v := by field_simp [vp.ne']; ring
    rw [eq]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) lo)
  constructor
  · have hi := term _ (range i).1
    have hj := term _ (range j).1
    change 1/(t i)≤1-a+a^2/(847/1000) at hi
    change 1/(t j)≤1-b+b^2/(847/1000) at hj
    change 1/(t i)+1/(t j)≤_
    nlinarith only [hi,hj,both,Eb,sums]
  · have prod : t i*t j=(1+a)*(1+b) := by dsimp [a,b]; ring
    have int : -(104/(100*45))/2≤a*b := by nlinarith only [sq_nonneg (a+b),both,Eb]
    have mulB : (7724/10000:ℝ)≤t i*t j := by rw [prod]; nlinarith only [sums,int]
    change 596/1000≤(t i*t j)^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr mulB) (show 0≤t i*t j+7724/10000 by linarith only [mulB])]

end
end VolumePaper.FixedEnd.PairLocal

