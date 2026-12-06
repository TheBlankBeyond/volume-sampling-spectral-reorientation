import VolumePaper.PairEndTerminalCorrection
import VolumePaper.PairEndTerminalSaving
import VolumePaper.PairEndTerminalOccupancyMixture
import VolumePaper.PairEndDirectRotatedCyclic
import VolumePaper.PairEndDirectLoads

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

theorem normalizedPrefix_box (m : ℕ) : 1/3≤normalizedPrefix m ∧ normalizedPrefix m≤1 := by
  constructor
  · have h := normalizedPrefix_strictAnti.antitone (show m≤3*m by omega)
    have a : normalizedPrefix (3*m) = ((m:ℝ)+1)/(3*((m:ℝ)+1)-2) := by
      simp [normalizedPrefix,Nat.mul_comm]
    rw [a] at h
    have p : 0<3*((m:ℝ)+1)-2 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    exact ((le_div_iff₀ p).mpr (by ring_nf; norm_num)).trans h
  · have h := normalizedPrefix_strictAnti.antitone (Nat.zero_le m)
    norm_num [normalizedPrefix] at h
    exact h

/-- The terminal occupancy lower bound on the actual normalized positive
spectrum, in the large-contrast and small-leading-tail branch. The first
two eigenvalues are allowed to differ arbitrarily. -/
theorem terminal_low_tail_target {m : ℕ} (v : Fin (2+(m+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑ j : Fin (m+1),v (j.natAdd 2)=1)
    (big : 54≤v ((1:Fin 2).castAdd (m+1))) (small : v ((0 : Fin (m+1)).natAdd 2)≤7/100)
    (c : ℝ) (c0 : 7/9≤c) (c1 : c≤1) (cR : 3*c≤2+normalizedPrefix m) :
    c<rho v 2 := by
  let A := v ((0 : Fin (m+1)).natAdd 2)
  let a := v ((0:Fin 2).castAdd (m+1))
  let b := v ((1:Fin 2).castAdd (m+1))
  let s := fun j : Fin (m+1) => v (j.natAdd 2)
  let g := (1:ℝ)/3-A
  have ap : 0<A := vp _
  have b0 : 0<b := vp _
  have a0 : 0<a := vp _
  have hb : 54≤b := big
  have sm : A≤7/100 := small
  have gp : 0≤g := by dsimp [g]; linarith only [sm]
  have hg : g≤max 0 ((1-A-2*A)/3) := (show g=(1-A-2*A)/3 by dsimp [g]; ring) ▸ le_max_right _ _
  have head (j : Fin 2) : b≤v (j.castAdd (m+1)) := ord (by
    change j.val≤1
    have := j.isLt
    omega)
  have tail (j : Fin m) : v (j.succ.natAdd 2)≤A := ord (by change 2+0≤2+(j.val+1); omega)
  obtain ⟨Y,z,yr,yt,_,zp,rt,_,tags,hx⟩ :=
    cyclic_rotated_physical_comparisons_tagged v vp ord mass b A b0 head ap.le tail le_rfl g gp hg
  norm_num at yr yt
  have yeq : Y=cyclicTailLoads s := by
    funext i
    exact tags i
  have ant : Antitone s := fun i j h => ord (by exact Nat.add_le_add_left h _)
  have rz := actual_terminal_cyclic_root_lower s ant (fun i => (vp _).le) mass ap z zp (yeq ▸ rt)
  obtain ⟨zL,zU⟩ := three_load_root Y A z yr ap.le zp yt rt
  have ordab : b≤a := head 0
  have wsum : ∑ q∈(univ.erase ((0:Fin 2).castAdd (m+1))).erase ((1:Fin 2).castAdd (m+1)),v q=1 := by
    have eql : (univ.erase ((0:Fin 2).castAdd (m+1))).erase ((1:Fin 2).castAdd (m+1)) =
        (univ.filter (fun q : Fin (2+(m+1)) => 2≤q.val)) := by
      ext q
      simp only [mem_filter,mem_univ,true_and,and_true,mem_erase,ne_eq,Fin.ext_iff,Fin.val_castAdd]
      change ((q.val≠1 ∧ q.val≠0) ↔ 2≤q.val)
      omega
    rw [eql,sum_filter]
    rw [Fin.sum_univ_add]
    simpa [Fin.val_castAdd,Fin.val_natAdd,show ∀i : Fin (m+1),¬2+i.val≤1 by intro i;omega] using mass
  have sy := terminal_physical_mean_saving v vp ((0:Fin 2).castAdd (m+1)) ((1:Fin 2).castAdd (m+1))
    (by intro eq; have hf := congrArg Fin.val eq; change (0:ℕ)=1 at hf; omega) wsum hb ordab
  change (28/25)*(1+b/a)<(7/9)*b*(3-y v 2) at sy
  have hp : 0≤b/a := div_nonneg b0.le a0.le
  have yf : 0<3-y v 2 := by
    by_contra! hn
    have non := mul_nonpos_of_nonneg_of_nonpos (show 0≤(7/9:ℝ)*b by positivity) hn
    nlinarith only [non,sy,hp]
  have precise : c*y v 2<1+(1+z)-(26/25+(17/40)*(b/a))/b := by
    have hc := mul_le_mul_of_nonneg_right c0 (mul_nonneg b0.le yf.le)
    have h : 26/25+(17/40)*(b/a)<b*(c*(3-y v 2)) := by
      nlinarith only [sy,hc,hp]
    have cover : (26/25+(17/40)*(b/a))/b<c*(3-y v 2) :=
      (div_lt_iff₀ b0).mpr (by simpa only [mul_comm] using h)
    linarith only [rz,cover,cR]
  let L := 1+(1+z)-(26/25+(17/40)*(b/a))/b
  have final := hx L (fun Q tr fl di => by
    have D : diagonal (fun j : Fin 2 => v (j.castAdd (m+1)))=diagonal ![a,b] := by
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [D,tr]
    have H := terminal_unequal_head_correction Q a b A g (1+z) hb ordab ap.le sm
      (by dsimp [g]; linarith only [sm]) (by dsimp [g]; linarith only [ap])
      (by linarith only [zL,ap]) (by linarith only [zU,sm]) tr fl di
    have H' : ((diagonal ![a,b]+Q)⁻¹*(Q*Q+A • Q)).trace≤(26/25+(17/40)*(b/a))/b :=
      (le_div_iff₀ b0).mpr ((mul_comm _ _).trans_le H)
    exact sub_le_sub_left H' _)
  have repeated : c*y v 2 < b+(∑ i : Fin (m+1), if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0) := by
    have ss : 0 ≤ ∑ i : Fin (m+1), if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0 :=
      sum_nonneg (fun i _ => by split <;> first | exact (vp _).le | exact le_rfl)
    have mp := universal_y_positive (by omega : 2<2+(m+1)) v vp
    have lm := mul_le_mul_of_nonneg_right c1 mp.le
    linarith only [ss,hb,lm,yf]
  exact (lt_div_iff₀ (universal_y_positive (by omega : 2<2+(m+1)) v vp)).mpr
    ((lt_min repeated precise).trans_le final)

theorem terminal_low_tail_physical {m : ℕ} (v : Fin (2+(m+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑ j : Fin (m+1),v (j.natAdd 2)=1)
    (big : 54≤v ((1:Fin 2).castAdd (m+1))) (small : v ((0 : Fin (m+1)).natAdd 2)≤7/100) :
    (2+normalizedPrefix m)/3<rho v 2 := by
  obtain ⟨lo,hi⟩ := normalizedPrefix_box m
  exact terminal_low_tail_target v vp ord mass big small _ (by linarith only [lo])
    (by linarith only [hi]) (by ring_nf; norm_num)

#print axioms terminal_low_tail_physical
end
end VolumePaper.PairEnd
