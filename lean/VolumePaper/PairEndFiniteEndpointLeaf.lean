import VolumePaper.PairEndFiniteEndpointBounds
import VolumePaper.PairEndFiniteEndpointBudget
import VolumePaper.PairEndFiniteGroupMerits

namespace VolumePaper.PairEnd.FiniteEndpoint
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd
noncomputable section

theorem target_value (r : ℕ) : (target (r+3):ℝ)=
    1+(1/3+2/(3*(roundedTailCount (r+3):ℝ))) := by
  let p := binCount (r+3)
  have eq : roundedTailCount (r+3)=3*p+1 := by dsimp [roundedTailCount,p,binCount];omega
  rw [eq]
  change ((((4*(3*(p:ℚ)+1)+2)/(3*(3*p+1))):ℚ):ℝ)=_
  push_cast
  have den : 0<3*(p:ℝ)+1 := by positivity
  field_simp [den.ne']
  ring

theorem endpoint_leaf_ratio {r : ℕ} (v : Fin (2+(r+3)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑j : Fin (r+3),v (j.natAdd 2))=1)
    {B : Box} {R k : ℚ} (ok : pass (r+3) R B k=true) (Rbig : (4:ℝ)≤R)
    (bR : (R:ℝ)≤v ((1:Fin 2).castAdd (r+3)))
    (point : inside B (v ((0:Fin (r+3)).natAdd 2)) (v ((1:Fin (r+3)).natAdd 2))) :
    let b := v ((1:Fin 2).castAdd (r+3))
    let a := v ((0:Fin 2).castAdd (r+3))
    let d := bounds (r+3) B k
    3*(1+b/a)*(1-d.u)/(1+2/(R:ℝ)+1/(2*(R:ℝ)^2))<b*(3-y v 2) →
      (1+(target (r+3):ℝ))/3<rho v 2 := by
  dsimp only
  intro saving
  let a := v ((0 : Fin 2).castAdd (r+3))
  let b := v ((1 : Fin 2).castAdd (r+3))
  let A := v ((0 : Fin (r+3)).natAdd 2)
  let J := v ((1 : Fin (r+3)).natAdd 2)
  let d := bounds (r+3) B k
  let t : ℝ := target (r+3)
  let p := binCount (r+3)
  let h := b/a
  have ab : b≤a := order (by change (0:ℕ)≤1;decide)
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have Jp : 0<J := vp _
  have JA : J≤A := order (by change 2+0≤2+1;decide)
  have gp := (leaf_geometry ok point).1
  have gg := (leaf_geometry ok point).2.1
  have head (j : Fin 2) : b≤v (j.castAdd (r+3)) := order (by change j.val≤1;omega)
  let w := fun j : Fin (r+2) => v (j.succ.natAdd 2)
  have wo : Antitone w := fun i j h' => order (by change 2+(i.val+1)≤2+(j.val+1);omega)
  have maxJ (j : Fin (r+2)) : w j≤J := order (by change 2+1≤2+(j.val+1);omega)
  have rest : A+∑j,w j=1 := by simpa only [Fin.sum_univ_succ] using mass
  have ranges := finite_bin_ranges (p:=p) (by dsimp [p,binCount];omega : r+2≤3*p) w (fun _ => (vp _).le) wo A J Jp.le maxJ rest
  obtain ⟨Y,z,raw,tot,_,zp,root,box,tags,all⟩ := finite_cyclic_rotated_comparisons v vp order mass b J bp head Jp.le maxJ JA
    d.g gp (fun i => gg.trans (ranges i).1)
  have yh (j) : 1/3≤Y j ∧ Y j≤1 := by norm_num at *;exact raw j
  have Yp (i) : 0<Y i := by linarith only [(yh i).1]
  let s := fun j : Fin (r+3) => v (j.natAdd 2)
  have yeq : Y=cyclicTailLoads s := funext tags
  have ant : Antitone s := fun _ _ h' => order (Nat.add_le_add_left h' _)
  have terminal := actual_terminal_cyclic_root_lower s ant (fun _ => (vp _).le) mass Ap z zp (yeq ▸ root)
  have finiteFloor := (normalizedPrefix_rounded_lower (r+2)).trans terminal
  have caps := three_load_root Y A z yh Ap.le zp tot root
  have cubic := three_load_cubic Y A z Yp zp tot root
  have yc (i) : (d.bottom:ℝ)≤Y i ∧ Y i≤d.top := by
    refine ⟨(leaf_geometry ok point).2.2.2.1.trans (box i).1,?_⟩
    apply le_trans _ (leaf_geometry ok point).2.2.2.2
    exact le_min (yh i).2 ((tags i) ▸ add_le_add_right (ranges i).2 _)
  have atTarget : t≤1+z := by
    dsimp only [t];rw [target_value]
    linarith only [finiteFloor]
  have eta := leaf_eta_bounds Y ok point tot cubic yc (by linarith only [caps.1,Ap]) atTarget caps.2
  have tlo : t≤(d.etaLo:ℝ) := by
    change (target (r+3):ℝ)≤((max (target (r+3)) (1+k):ℚ):ℝ)
    push_cast; exact le_max_left _ _
  have tpos : 0<1+t := by dsimp [t];rw [target_value];positivity
  have hpos : 0≤h := div_nonneg bp.le (bp.trans_le ab).le
  have hone : h≤1 := (div_le_one (bp.trans_le ab)).mpr ab
  let L := loss B.a1 d.g d.etaLo d.etaHi h
  let E := 1+(1+z)-L/b
  let S := 3*(1+h)*(1-d.u)/(1+2/(R:ℝ)+1/(2*(R:ℝ)^2))
  have saved : S<b*(3-y v 2) := saving
  have slack : (R:ℝ)*(d.etaLo-t)+(1+t)/3*S≥L := by
    have bd := leaf_budget ok hpos hone
    change L≤allowance R t d.etaLo d.u h at bd
    apply bd.trans_eq
    dsimp [S,allowance];ring
  have Ehigh : (1+t)/3*y v 2<E := finite_head_reconstruct b R (1+z) E d.etaLo t (y v 2) (L/b) S L
    bp (by linarith only [Rbig]) bR eta.1 tlo tpos slack saved (by field_simp [bp.ne'];exact le_rfl) rfl
  have diag : diagonal (fun j : Fin 2 => v (j.castAdd (r+3)))=diagonal ![a,b] := by
    congr 1;funext i;fin_cases i <;> rfl
  have bound := all E (by
    intro Q tr fl rt
    have cm := leaf_loss_dominates Q (a:=a) (b:=b) bp ab Ap.le point.2.1 gp eta.1 eta.2 tr fl rt
    rw [diag,tr]
    have T : ((diagonal ![a,b]+Q)⁻¹*(Q*Q+A • Q)).trace≤L/b :=
      (le_div_iff₀ bp).mpr (by rw [mul_comm];exact cm)
    dsimp only [E];linarith only [T])
  have yp := universal_y_positive (by omega : 2<2+(r+3)) v vp
  have ym := direct_normalized_mean (r:=1) v vp mass
  norm_num at ym
  change y v 2≤3*(b+1/2)/(b+1) at ym
  have y3 : y v 2≤3 := ym.trans ((div_le_iff₀ (by linarith only [bp])).mpr (by linarith))
  have t2 : t≤2 := by
    dsimp only [t];rw [target_value]
    have mn : (1:ℝ)≤roundedTailCount (r+3) := by exact_mod_cast (show 1≤roundedTailCount (r+3) by unfold roundedTailCount;omega)
    have u : (2:ℝ)/(3*(roundedTailCount (r+3):ℝ))≤2/3 := by
      apply (div_le_iff₀ (by positivity)).mpr;linarith only [mn]
    linarith only [u]
  have rep : (1+t)/3*y v 2<b+(∑i : Fin (r+3),if (2 : ℕ) ≤ i.val then v (i.natAdd 2) else 0) := by
    have yn := mul_le_mul_of_nonneg_right (show (1+t)/3≤1 by linarith only [t2]) yp.le
    have tail : 0≤∑i : Fin (r+3),if (2 : ℕ) ≤ i.val then v (i.natAdd 2) else 0 :=
      sum_nonneg (fun i _ => by split <;> first | exact (vp _).le | exact le_rfl)
    linarith only [yn,y3,Rbig,bR,tail]
  exact (lt_div_iff₀ yp).mpr ((lt_min rep Ehigh).trans_le bound)

end
end VolumePaper.PairEnd.FiniteEndpoint

