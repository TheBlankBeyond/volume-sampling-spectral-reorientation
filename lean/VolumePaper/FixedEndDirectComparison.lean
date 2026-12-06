import VolumePaper.FixedEndBandControls
import VolumePaper.FixedEndBands
import VolumePaper.FixedEndBandSplit
import VolumePaper.FixedEndSmallTail
import VolumePaper.FixedEndDirectInfimum

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology Classical
noncomputable section

private theorem trialRatio {r k : ℕ} (a : Fin r→ℝ) (ha : ∀ j,0<a j) (s : ℝ) (hs : 0<s) :
    directTrialAt a s k=s*(1+(extendedDesign k (s • (diagonal a)⁻¹)).toReal)/trialMeanAt a s k := by
  unfold directTrialAt trialMeanAt
  field_simp [(trial_coefficient_positive a ha s hs k).ne',(trial_coefficient_positive a ha s hs (k+1)).ne']

/-- Uniform direct lower comparison including both possible far-tail
mass regimes and the variational infimum restricted to the computable
rank cap. -/
theorem bounded_rank_direct_comparison {k M n : ℕ} (hk : 0<k) (hM : 8*(k+1)≤M)
    (v : Fin n → ℝ) (hv : ∀ j,0<v j) (order : Antitone v)
    (norm : massAfter v k=1) (y1 : 1≤y v k) :
    let R := bandRank k M (M+1)
    R+(R+1).choose 2+1≤n →
    directInfimum k (Set.Iic R)-(3+2*((k:ℝ)+1))*(M:ℝ)⁻¹≤rho v k := by
  let R := bandRank k M (M+1)
  let L := directInfimum k (Set.Iic R)
  let θ := (M:ℝ)⁻¹
  let η := ((k:ℝ)+1)*θ
  dsimp only
  intro hn
  change R+(R+1).choose 2+1≤n at hn
  have mpos : 0<M := by omega
  have mp : (0:ℝ)<M := by exact_mod_cast mpos
  have θp : 0<θ := inv_pos.mpr mp
  have sz : 8*((k:ℝ)+1)≤M := by exact_mod_cast hM
  have theta2 : 2*θ<1 := by dsimp [θ]; rw [←div_eq_mul_inv,div_lt_one mp]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have theta3 : 0≤1-3*θ := by
    apply sub_nonneg.mpr
    dsimp [θ]; rw [←div_eq_mul_inv,div_le_one mp]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have eta2 : 0≤1-2*η := by
    apply sub_nonneg.mpr
    dsimp [η,θ]; rw [←mul_assoc,←div_eq_mul_inv,div_le_one mp]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have ep : 0≤η := mul_nonneg (by positivity) θp.le
  have L0 : 0≤L := (directInfimum_bounds k _).1
  have L1 : L≤1 := (directInfimum_bounds k _).2.1
  obtain ⟨r,b,kr,rb,br,room,gap,far⟩ := affordable_direct_band hk mpos (show R≤n by omega) v
    (fun j => (hv j).le) order norm
  change b≤R at br
  have bn : b≤n := by omega
  have rp : 0<r := by omega
  have dim : (r+1).choose 2≤(R+1).choose 2 := Nat.choose_le_choose _ (by omega)
  have pdim : (r+1).choose 2≤n := by omega
  have rdim : (r+1).choose 2≤r+(n-b) := by omega
  let e := Fin.castLEEmb (show r≤n by omega)
  let a := v ∘ e
  have ap j : 0<a j := hv _
  have am : Antitone a := fun i j h => order (show e i≤e j from h)
  obtain ⟨E,w,ew,wo,head,tail,band⟩ := physical_band_split rb.le bn v order
  have wp j : 0<w j := by rw [ew]; exact hv _
  let S := massAfter v b
  let Z := massAfter v r-massAfter v b
  have zl : Z≤θ := gap
  have ss : (∑ j : Fin (n-b),w (j.natAdd r))=S := by
    simp_rw [tail]
    have full := split_mass_after v (r:=b) (b:=n) bn le_rfl
    have zero : massAfter v n=0 := by simp [massAfter,fun j : Fin n => not_le.mpr j.isLt]
    rwa [zero,add_zero] at full
  have zsum : (∑ j : Fin (b-r),v (E (.inr j)))=Z := by
    simp_rw [band]
    have full := split_mass_after v rb.le bn
    dsimp [Z]; linarith
  have ha : (fun j : Fin r => w (j.castAdd (n-b)))=a := funext head
  have retained := band_deletion_physical_mean (show k≤r+(n-b) by omega) E v hv
  rw [←ew,zsum] at retained
  have xmax : x w k≤x v k := by
    rw [ew]
    exact MultiEnd.prefix_subgame (by omega) (by omega) E v hv
  have Y0 : 0<y v k := by linarith
  have common : (1-3*θ)*(1-2*η)*L*y v k≤x v k := by
    by_cases small : S<θ
    · have ym := band_deletion_physical_mean kr.le (@finSumFinEquiv r (n-b)) w wp
      change y w k≤y (fun i : Fin r => w (i.castAdd (n-b))) k+((k:ℝ)+1)*∑ j : Fin (n-b),w (j.natAdd r) at ym
      rw [ha,ss] at ym
      have lm : L≤x v k/y a k := by
        by_contra! bad
        let ε := (L-x v k/y a k)/2
        have εp : 0<ε := by dsimp [ε]; linarith
        obtain ⟨s,sp,up⟩ := small_tail_trial kr (by omega) pdim e v hv ε εp
        have inf := directInfimum_le_trial (k:=k) (show r∈Set.Iic R from rb.le.trans br) rp a ap am s sp
        change L≤_ at inf
        change directTrialAt a s k<_ at up
        dsimp [ε] at up
        linarith
      have ya := universal_y_positive kr a ap
      have ci := (le_div_iff₀ ya).mp lm
      have bound : (1-2*η)*y v k≤y a k := by
        have p := mul_le_mul_of_nonneg_left (show Z+S≤2*θ by linarith) (by positivity : 0≤(k:ℝ)+1)
        have v0 := mul_nonneg (show 0≤2*η by positivity) (sub_nonneg.mpr y1)
        dsimp only [η] at *
        nlinarith only [ym,retained,p,v0]
      have gain := mul_le_mul_of_nonneg_left bound L0
      have scaled : (1-3*θ)*((1-2*η)*y v k*L)≤(1-2*η)*y v k*L :=
        mul_le_of_le_one_left (mul_nonneg (mul_nonneg eta2 Y0.le) L0) (by linarith)
      nlinarith only [ci,gain,scaled]
    · have sp : 0<S := θp.trans_le (le_of_not_gt small)
      let d : ℝ := (r+1).choose 2
      have dp : 1≤d := by
        have h : 0<(r+1).choose 2 := Nat.choose_pos (by omega)
        dsimp [d]; exact_mod_cast h
      obtain ⟨δ,p,dpos,pp,u1,u2,u3,u4,ceiling⟩ := direct_band_controls
        (k:ℝ) d M (b-k:ℕ) S (by exact_mod_cast hk) dp (by exact_mod_cast mpos)
        (by dsimp [d]; exact_mod_cast room) (le_of_not_gt small)
      have wc (j : Fin (r+(n-b))) (hj : j∈(matchedPositions (Fin.castLEEmb (Nat.le_add_right r (n-b))))ᶜ) : w j/S≤δ := by
        have idx : r≤j.val := Nat.le_of_not_gt (fun h => (mem_compl.mp hj) ((mem_initial_heads _ j).mpr h))
        let z : Fin (n-b) := ⟨j.val-r,by have := j.isLt; omega⟩
        have jz : j=z.natAdd r := Fin.ext (by change j.val=r+(j.val-r); omega)
        rw [jz,tail]
        exact ceiling _ (far _ (by simp))
      have large := large_tail_trial rp (show k≤r+(n-b) by omega) rdim w wp wo S sp ss δ p θ dpos.le pp
        θp theta2 wc u1 u2 u3 u4
      dsimp only at large
      rw [ha] at large
      let F := S*(1+(extendedDesign k (S • (diagonal a)⁻¹)).toReal)
      let Y := trialMeanAt a S k
      have yp : 0<Y := div_pos (mul_pos (by positivity) (trial_coefficient_positive a ap S sp _))
        (trial_coefficient_positive a ap S sp _)
      have inf := directInfimum_le_trial (k:=k) (show r∈Set.Iic R from rb.le.trans br) rp a ap am S sp
      rw [trialRatio (k:=k) a ap S sp] at inf
      change L≤F/Y at inf
      have ci := (le_div_iff₀ yp).mp inf
      have bound : (1-2*η)*y v k≤Y := by
        have p := mul_le_mul_of_nonneg_left zl (by positivity : 0≤(k:ℝ)+1)
        have v0 := mul_nonneg (show 0≤2*η by positivity) (sub_nonneg.mpr y1)
        have s : y w k≤Y := large.2
        dsimp only [η] at *
        nlinarith only [s,retained,p,v0,ep]
      have scaled := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left bound L0).trans ci) theta3
      have g : (1-3*θ)*F≤x v k := by dsimp [F]; nlinarith only [large.1,xmax]
      nlinarith only [g,scaled]
  have mult := (le_div_iff₀ Y0).mpr common
  change L-(3+2*((k:ℝ)+1))*θ≤x v k/y v k
  have slack := mul_le_mul_of_nonneg_left L1 (show 0≤3*θ+2*η by positivity)
  have prod := mul_nonneg (mul_nonneg θp.le ep) L0
  dsimp only [η] at mult slack prod
  nlinarith only [mult,slack,prod]

end
end VolumePaper.FixedEnd
