import VolumePaper.MultiEndDirectHeadSubgame
import VolumePaper.MultiEndDirectRankBuffer
import VolumePaper.MultiEndDirectFiniteScales

namespace VolumePaper.MultiEnd
open Real Filter Finset VolumePaper.Model
open scoped Topology BigOperators

/-- Pointwise data produced by thresholding the heads and clipping the
original tail of the normalized direct problem. -/
structure DirectOriginalCut {k m : ℕ} (r : ℕ) (v : Fin (k+m)→ℝ) (w : Fin m→ℝ)
    (C M ε : ℝ) : Prop where
  rank : r≤k
  loss : (k:ℝ)-r≤(1+omissionRoot k)*M
  floor : ∀i : Fin k,i.val<r → omissionRoot k≤v (i.castAdd m)
  base : 1≤∑i : Fin m,v (i.natAdd k)
  bound : (∑i : Fin m,v (i.natAdd k))≤M
  order : Antitone w
  positive (i) : 0<w i
  cap (i) : w i≤C/(k:ℝ)
  phys (i) : w i≤v (i.natAdd k)
  retained : (∑i : Fin m,v (i.natAdd k))-ε≤∑i,w i

theorem direct_original_sequence_cut {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n i,0<v n i) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A ε : ℝ} (ap : 0<A) (ep : 0<ε) (kg : Tendsto k atTop atTop)
    (side : ∀ᶠn in atTop,k n≤m n) (hard : ∀ᶠn in atTop,sqrt (k n:ℝ)*rho (v n) (k n)≤A) :
    ∃ C M : ℝ,0<C ∧ 0<M ∧ ∃(r : ℕ→ℕ) (w : ∀n,Fin (m n)→ℝ),
      (∀n,r n≤k n) ∧ ∀ᶠn in atTop,DirectOriginalCut (r n) (v n) (w n) C M ε := by
  obtain ⟨C,M,cp,mp,d,get⟩ := direct_sharp_cut ap ep
  let r (n) := selectedRetained (omissionRoot (k n)) (fun i : Fin (k n)=>v n (i.castAdd (m n)))
  let w (n) := selectedTailClip C (v n)
  refine ⟨C,M,cp,mp,r,w,fun n=>?_,?_⟩
  · simpa [r,selectedRetained] using card_le_univ
      ((univ : Finset (Fin (k n))).filter (fun i=>omissionRoot (k n)≤v n (i.castAdd (m n))))
  filter_upwards [kg.eventually_ge_atTop d,side,hard] with n big cmp good
  obtain ⟨rk,loss,floor,base,bound,order,axes,mass⟩ :=
    get (k n) (m n) big cmp (v n) (vp n) (ord n) (norm n) good
  exact ⟨rk,loss,floor,base,bound,order,fun i=>(axes i).1,fun i=>(axes i).2.1,fun i=>(axes i).2.2,mass⟩

theorem direct_normalized_upper {k m : ℕ} (v : Fin (k+m)→ℝ)
    (vp : ∀i,0<v i) (norm : elementary v (k+1)=elementary v k) (kp : 0<k)
    {A : ℝ} (ap : 0≤A) (hard : sqrt (k:ℝ)*rho v k≤A) :
    x v k≤2*A*sqrt (k:ℝ) := by
  have ep := (universal_elementary_positive (by omega : k≤k+m) v vp).ne'
  have yk : y v k=(k:ℝ)+1 := by unfold y;rw [norm];field_simp
  rw [rho,yk,←mul_div_assoc] at hard
  have bound := (div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).mp hard
  have sk : 0<sqrt (k:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr kp)
  have one : (1:ℝ)≤k := by exact_mod_cast kp
  apply (le_of_mul_le_mul_left (a:=sqrt (k:ℝ)) _ sk)
  nlinarith only [bound,mul_le_mul_of_nonneg_left one ap,
    congrArg (fun t : ℝ=>A*t) (sq_sqrt (Nat.cast_nonneg k))]

theorem direct_minimizing_room {k r : ℕ} {A M L cost : ℝ} (price : 0<L)
    (rng : directRankMargin A M k≤r) (eqL : L=omissionRoot k)
    (cut : (k:ℝ)-r≤(1+L)*M) (hard : cost≤2*A*sqrt (k:ℝ))
    (M0 : 0≤M) (A0 : 0≤A) :
    ((r-directRankMargin A M k:ℕ):ℝ)≤2*r-k-2*cost/L := by
  have ceil : 2*(1+L)*M+8*A*sqrt (k:ℝ)/L≤(directRankMargin A M k:ℝ) := by
    rw [eqL];exact Nat.le_ceil _
  have c := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hard (by norm_num : (0:ℝ)≤2)) price.le
  have ex : 0≤4*A*sqrt (k:ℝ)/L := by positivity
  have mx : 0≤(1+L)*M := by positivity
  rw [show 2*(1+L)*M=2*((1+L)*M) by ring,
    show 8*A*sqrt (k:ℝ)/L=2*(4*A*sqrt (k:ℝ)/L) by ring] at ceil
  rw [show 2*(2*A*sqrt (k:ℝ))/L=4*A*sqrt (k:ℝ)/L by ring] at c
  rw [Nat.cast_sub rng]
  linarith only [ceil,cut,c,ex,mx]

#print axioms direct_original_sequence_cut
#print axioms direct_normalized_upper
#print axioms direct_minimizing_room
end VolumePaper.MultiEnd
