import VolumePaper.FixedBetaTwo
import VolumePaper.ExpansionPairs
import VolumePaper.UniversalInfimum
import VolumePaper.BoundaryFull
import VolumePaper.DiffuseFinite

namespace VolumePaper.PairEnd
open VolumePaper.Model VolumePaper.Design VolumePaper.PairTail Filter Finset
open scoped Topology

/-- Both sides of the physical pair game have an exact finite upper estimate
from the same rank-two projector boundary. -/
theorem finite_upper {n : ℕ} (hn : 4 ≤ n) :
    C n 2 ≤ 7/9 + 2/(9*((n:ℝ)-2)) ∧
    C n (n-2) ≤ 2*n/(3*((n:ℝ)-1)) := by
  let e : Fin 2 ↪ Fin n := Fin.castLEEmb (by omega)
  have eq := complement_basis_identity (by decide : 0<2) (n := n) (by omega) e
  have ub := (design_round (d := 2) (n := n) (by omega)).2
  rw [beta_two] at ub
  have H := (projector_boundary (n := n) (by decide : 1 ≤ 2) (by omega)).2
  have G := (projector_boundary (n := n) (k := n-2) (by omega) (by omega)).2
  rw [eq,Nat.cast_sub (by omega : 2≤n)] at H
  rw [show n-(n-2)=2 by omega,Nat.cast_sub (by omega : 2≤n)] at G
  have hN : (4:ℝ)≤n := by exact_mod_cast hn
  push_cast at H G eq ub
  constructor
  · apply H.trans
    have hd : 0 < (n:ℝ)-2 := by linarith
    apply (div_le_iff₀ (by positivity)).2
    have cancel : 2/(9*((n:ℝ)-2))*(((n:ℝ)-2)*3)=2/3 := by field_simp [hd.ne']; ring
    linarith only [ub,cancel]
  · apply G.trans
    have hd : 0 < ((n:ℝ)-2+1) := by linarith
    have hd' : 0 < ((n:ℝ)-1) := by linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right ub hd'.le]

/-- The three-dimensional endpoint, including every positive spectrum. -/
theorem dimension_three :
    C 3 2 = 1 ∧ ∀ v : Fin 3 → ℝ, (∀ i, 0<v i) → rho v 2 = 1 := by
  have h (v : Fin 3 → ℝ) (hv : ∀ i, 0<v i) : rho v 2=1 :=
    universal_codimension_one (by decide : 2≤3) v hv
  refine ⟨le_antisymm ?_ ?_,h⟩
  · exact (universal_C_le_rho (by decide : 2<3) (fun _ => 1) (fun _ => zero_lt_one)).trans
      (h (fun _ => 1) (fun _ => zero_lt_one)).le
  · unfold C
    apply le_csInf
    · exact ⟨rho (fun _ : Fin 3 => 1) 2,fun _ => 1,fun _ => zero_lt_one,rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (h v hv).ge

/-- A direct physical endpoint without any interval certificate. At a second
head at most one tenth of the tail, this gives 9/11 uniformly in dimension
and in the first eigenvalue. -/
theorem small_second_head {m : ℕ} (hm : 0<m) (v : Fin (m+2) → ℝ)
    (hv : ∀ i, 0<v i) (hs : Antitone v) (hb : 10*v 1 ≤ S₂ v) :
    9/11 ≤ rho v 2 := by
  have tail : S₂ v = ∑ i : Fin m, v i.succ.succ := by
    unfold S₂
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [tailEv,Fin.val_succ]
  have hmass : (∑ i : Fin (m+1), v i.succ) = v 1 + S₂ v := by
    rw [Fin.sum_univ_succ,tail]
    rfl
  have hpos : 0<v 1+S₂ v := by linarith [hv 1]
  have hh := (VolumePaper.Diffuse.diffuse_finite (n:=m) (k:=2) (by decide)
    (by omega) v hv hs).1
  rw [hmass] at hh
  apply le_trans _ hh
  norm_num
  have bound : 2*v 1/(v 1+S₂ v) ≤ 2/11 := (div_le_iff₀ hpos).2 (by linarith)
  linarith

/-- The upper direction for the first order direct spectral characterization,
quantified over arbitrary dimension sequences and actual maximin ratios. -/
theorem direct_first_upper {N : ℕ → ℕ} (hn : ∀ j, 3 ≤ N j)
    (v : ∀ j, Fin (N j) → ℝ) (hv : ∀ j i, 0<v j i) (hs : ∀ j, Antitone (v j))
    (hA : Tendsto (fun j => v j ⟨2,by have := hn j; omega⟩ / S₂ (v j)) atTop (𝓝 0))
    (hH : Tendsto (fun j => S₂ (v j) / v j ⟨1,by have := hn j; omega⟩) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, rho (v j) 2 < 7/9 + ε := by
  let A := fun j => v j ⟨2,by have := hn j; omega⟩ / S₂ (v j)
  let H := fun j => S₂ (v j) / v j ⟨1,by have := hn j; omega⟩
  change Tendsto A _ _ at hA
  change Tendsto H _ _ at hH
  have ha : Tendsto (fun j => (7+2*A j)/9) atTop (𝓝 (7/9:ℝ)) := by
    convert (tendsto_const_nhds (x := (7:ℝ))).add (hA.const_mul 2) |>.div_const 9 using 1 <;> norm_num
  have hb : Tendsto (fun j => 1+2*H j+(H j)^2/2) atTop (𝓝 (1:ℝ)) := by
    convert ((tendsto_const_nhds (x := (1:ℝ))).add (hH.const_mul 2)).add ((hH.pow 2).div_const 2) using 1 <;> norm_num
  have hh := ha.mul hb
  rw [mul_one] at hh
  intro ε he
  filter_upwards [(tendsto_order.1 hh).2 (7/9+ε) (by linarith)] with j hj
  exact (ExpansionPairs.direct_pair_ratio_upper (hn j) (v j) (hv j) (hs j)).trans_lt hj

/-- At second order the error above the finite direct target, multiplied by
the number of tail coordinates, is eventually smaller than every positive ε. -/
theorem direct_second_upper {N : ℕ → ℕ} (hn : ∀ j, 3 ≤ N j)
    (v : ∀ j, Fin (N j) → ℝ) (hv : ∀ j i, 0<v j i) (hs : ∀ j, Antitone (v j))
    (hN : Tendsto (fun j => (N j:ℝ)-2) atTop atTop)
    (hA : Tendsto (fun j => ((N j:ℝ)-2)*(v j ⟨2,by have := hn j; omega⟩ / S₂ (v j)))
      atTop (𝓝 1))
    (hH : Tendsto (fun j => ((N j:ℝ)-2)*(S₂ (v j) / v j ⟨1,by have := hn j; omega⟩))
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop,
      ((N j:ℝ)-2)*(rho (v j) 2-(7/9 + 2/(9*((N j:ℝ)-2)))) < ε := by
  let m := fun j => (N j:ℝ)-2
  let A := fun j => v j ⟨2,by have := hn j; omega⟩ / S₂ (v j)
  let H := fun j => S₂ (v j) / v j ⟨1,by have := hn j; omega⟩
  have hm (j) : 0 < m j := by
    have h : (3:ℝ) ≤ N j := by exact_mod_cast hn j
    dsimp [m]; linarith
  change Tendsto m _ _ at hN
  change Tendsto (fun j => m j*A j) _ _ at hA
  change Tendsto (fun j => m j*H j) _ _ at hH
  have ha : Tendsto A atTop (𝓝 0) :=
    (hA.div_atTop hN).congr (fun j => by field_simp [(hm j).ne'])
  have hh : Tendsto H atTop (𝓝 0) :=
    (hH.div_atTop hN).congr (fun j => by field_simp [(hm j).ne'])
  have limit : Tendsto (fun j => 2*(m j*A j-1)/9 +
      ((7+2*A j)/9)*(2*(m j*H j)+(m j*H j)*H j/2)) atTop (𝓝 0) := by
    convert (((hA.sub_const 1).const_mul 2).div_const 9).add
      ((((tendsto_const_nhds (x := (7:ℝ))).add (ha.const_mul 2)).div_const 9).mul
      ((hH.const_mul 2).add ((hH.mul hh).div_const 2))) using 1 <;> norm_num
  intro ε hε
  filter_upwards [(tendsto_order.1 limit).2 ε hε] with j hj
  have up := ExpansionPairs.direct_pair_ratio_upper (hn j) (v j) (hv j) (hs j)
  change rho (v j) 2 ≤ (7+2*A j)/9*(1+2*H j+(H j)^2/2) at up
  change m j * (rho (v j) 2 - (7/9+2/(9*m j))) < ε
  apply lt_of_le_of_lt _ hj
  have cancel : m j*(2/(9*m j))=2/9 := by field_simp [(hm j).ne']
  nlinarith only [mul_le_mul_of_nonneg_left up (hm j).le,cancel]


/-- In every allowed multiple of three the two actual positive matched rays
converge to their respective rational endpoints. This statement keeps an
explicit spectrum parameter on both sides. -/
theorem divisible_matched_limits {n : ℕ} (hn : 4≤n) (hdiv : 3∣n) :
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 (7/9+2/(9*((n:ℝ)-2)))) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n (n-2))) t) (n-2))
      (𝓝[>] (0:ℝ)) (𝓝 (2*n/(3*((n:ℝ)-1)))) := by
  let e : Fin 2 ↪ Fin n := Fin.castLEEmb (by omega)
  have exactF (t : ℝ) (ht : 0<t) :
      ProjectorLimit.ridgeSup n 2 t = PairSharp.F n t := by
    have h := (PairSharp.pair_laws hn e ht).omit_sharp.mpr hdiv
    rw [matched_numerator e (by omega) ht] at h
    rw [←h]
    unfold ProjectorLimit.ridgeSup ridgeMaximum
    congr 1
    ext z
    simp [ridgeMinimum,ProjectorLimit.ridgeMinimum,ProjectorLimit.costSet,ridgeCost,ProjectorLimit.ridgeCost]
  have hF : Tendsto (PairSharp.F n) (𝓝[>] 0) (𝓝 (4*(n:ℝ)/3)) := by
    have hc : ContinuousAt (PairSharp.F n) 0 := by unfold PairSharp.F; fun_prop (disch := norm_num)
    simpa [PairSharp.F] using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto (s := Set.Ioi (0:ℝ))
  have B_eq : B n 2=4*(n:ℝ)/3 := tendsto_nhds_unique
    (ProjectorLimit.ridgeSup_tendsto (n:=n) (d:=2) (by omega))
    (hF.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (exactF t ht).symm))
  have hR : (4:ℝ)≤n := by exact_mod_cast hn
  have h2 := complement_basis_identity (by decide : 0<2) (n:=n) (by omega) e
  rw [B_eq] at h2
  constructor
  · have h := (projector_boundary (k:=2) (n:=n) (by omega) (by omega)).1
    rw [h2,Nat.cast_sub (by omega : 2≤n)] at h
    convert h using 2 <;> push_cast <;> field_simp [show (n:ℝ)-2≠0 by linarith] <;> ring
  · have h := (projector_boundary (k:=n-2) (n:=n) (by omega) (by omega)).1
    convert h using 2
    rw [show n-(n-2)=2 by omega,B_eq,Nat.cast_sub (by omega : 2≤n)]
    push_cast
    rw [show (n:ℝ)-2+1=n-1 by ring]
    field_simp [show (n:ℝ)-1≠0 by linarith] <;> ring

end VolumePaper.PairEnd

