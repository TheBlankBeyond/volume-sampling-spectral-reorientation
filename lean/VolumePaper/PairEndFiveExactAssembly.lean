import VolumePaper.PairEndFiveFrameReorder
import VolumePaper.PairEndFiveFrameLocalTheorem
import VolumePaper.PairEndFiveFrameBalanced
import VolumePaper.PairEndDirectRoundedBracket
import VolumePaper.PairEndPhysicalPairBranches

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model VolumePaper.FixedEnd VolumePaper.FixedEnd.PairLocal
open scoped BigOperators Topology
noncomputable section

def fiveFrameParameter : ℝ := Real.sqrt ((Real.sqrt 17-1)/4)
def fiveDirectConstant : ℝ := (11+Real.sqrt 17)/18

theorem five_frame_parameter :
    0<fiveFrameParameter ∧ 2*fiveFrameParameter^4+fiveFrameParameter^2=2 ∧
    0<(2-fiveFrameParameter^2)/8 ∧ ((2-fiveFrameParameter^2)/8)⁻¹=(9+Real.sqrt 17)/2 := by
  have R : (Real.sqrt 17)^2=17 := Real.sq_sqrt (by norm_num)
  have l : 1<Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have u : Real.sqrt 17<9 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  let a := fiveFrameParameter
  have pos : 0<a := Real.sqrt_pos.2 (by linarith only [l])
  have a2 : a^2=(Real.sqrt 17-1)/4 := Real.sq_sqrt (by linarith only [l])
  have q : 2*a^4+a^2=2 := by
    rw [show a^4=(a^2)^2 by ring,a2]
    nlinarith only [R]
  have t : 0<(2-a^2)/8 := by rw [a2];linarith only [u]
  refine ⟨pos,q,t,?_⟩
  change ((2-a^2)/8)⁻¹=(9+Real.sqrt 17)/2
  rw [←one_div,div_eq_iff t.ne',a2]
  nlinarith only [R]

theorem five_frame_exact_of_tree (T : FiveFrameExterior.Tree)
    (checked : FiveFrameExterior.checkTree FiveFrameExterior.outer T=true) :
    B 5 2=(9+Real.sqrt 17)/2 := by
  obtain ⟨p,eq,tp,ident⟩ := five_frame_parameter
  apply le_antisymm _ balanced_five_frame_lower
  unfold B
  apply csSup_le
  · obtain ⟨U,h⟩ := ProjectorLimit.exists_parseval (by decide : 2≤5)
    exact ⟨basisCost U,U,h,rfl⟩
  rintro _ ⟨U,hU,rfl⟩
  rw [←ident]
  apply FiveFrameReorder.five_frame_upper_of_chart _ tp _ U hU
  intro x inside order cap
  rcases FiveFrameExterior.tree_sound T x order cap p eq _ inside checked with h|h
  · exact h
  · exact FiveFrameLocal.local_chart_certificate p eq x h

theorem five_direct_boundary_of_frame (frame : B 5 2=(9+Real.sqrt 17)/2) :
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (by decide : 3≤5)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 fiveDirectConstant) ∧ C 5 2≤fiveDirectConstant := by
  have h := projector_boundary (n:=5) (k:=2) (by decide) (by decide)
  have comp := Design.complement_basis_identity (n:=5) (d:=2) (by decide) (by decide)
    (Fin.castLEEmb (by decide : 2≤5))
  norm_num at comp h
  rw [comp,frame] at h
  convert h using 1 <;> unfold fiveDirectConstant <;> ring_nf

theorem five_direct_strict_from_domains
    (compact : ∀ v : Fin 5→ℝ,(∀i,0<v i) → Antitone v → v 2+v 3+v 4=1 →
      v 1≤21 → fiveDirectConstant<rho v 2)
    (large : ∀ v : Fin 5→ℝ,(∀i,0<v i) → Antitone v → v 2+v 3+v 4=1 →
      21≤v 1 → fiveDirectConstant<rho v 2) :
    ∀ v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2 := by
  intro v vp
  let σ := Tuple.sort (fun i => -v i)
  let w := fun i => v (σ i)
  have ord : Antitone w := fun i j h =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v i) h)
  have wp (i : Fin 5) : 0<w i := vp _
  let S := w 2+w 3+w 4
  have sp : 0<S := add_pos (add_pos (wp 2) (wp 3)) (wp 4)
  let z : Fin 5→ℝ := fun i => w i/S
  have zp (i : Fin 5) : 0<z i := div_pos (wp i) sp
  have zo : Antitone z := fun i j h => div_le_div_of_nonneg_right (ord h) sp.le
  have mass : z 2+z 3+z 4=1 := by
    dsimp [z]
    rw [←add_div,←add_div]
    exact div_self sp.ne'
  have eql : rho z 2=rho w 2 := by
    simpa only [z,div_eq_inv_mul] using physical_rho_scale (by decide : 2≤5) w wp S⁻¹ (inv_pos.mpr sp)
  have low := (le_total (z 1) 21).elim (compact z zp zo mass) (large z zp zo mass)
  exact low.trans_eq (eql.trans (rho_permute v σ 2))

theorem five_direct_exact_of_branches (frame : B 5 2=(9+Real.sqrt 17)/2)
    (lower : ∀ v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2) :
    C 5 2=fiveDirectConstant ∧
    (∀ v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (by decide : 3≤5)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 fiveDirectConstant) := by
  obtain ⟨lim,up⟩ := five_direct_boundary_of_frame frame
  exact ⟨le_antisymm up (physical_C_lower_of_ordered (by decide) _ (fun v vp _ => (lower v vp).le)),
    lower,lim⟩

#print axioms five_frame_exact_of_tree
#print axioms five_direct_exact_of_branches
end
end VolumePaper.PairEnd
