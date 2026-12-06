import VolumePaper.PairEndFiveWeakPhysicalSaving
import VolumePaper.PairEndFiveWeakSound
import VolumePaper.PairEndFiveWeakLayout
import VolumePaper.PairEndFiveWeakCorrection
import VolumePaper.PairEndFiveWeakInterpolation
import VolumePaper.PairEndFiveWeakTree00

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd VolumePaper.PairEnd.Cover
open scoped BigOperators Classical
noncomputable section

theorem endpoint_of_cover (covered : ∀x y,Domain x y → Covered x y)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (big : 21≤v 1) :
    (11+Real.sqrt 17)/18<rho v 2 := by
  obtain ⟨p,eA,eB,eF⟩ := make_state v vp ord mass
  have domain : Domain p.A p.B := by
    have ord := p.order
    have ap := p.ap
    have bp := p.bp
    have fp := p.fp
    have eq := p.total
    exact ⟨by linarith [ord.1,ord.2],by linarith,by linarith [ord.1],ord.2,by linarith,
      by linarith [ord.2],bp.le⟩
  obtain ⟨W,good,AW,BW⟩ := covered _ _ domain
  obtain ⟨var,checks⟩ := checked_weak_axis W p AW BW good
  have ATotal : p.A+∑i,p.T i=1 := by
    rw [Fin.sum_univ_three];change p.A+(p.B+p.F+0)=1;linarith only [p.total]
  obtain ⟨V,vorth,inter⟩ := prescribed_interpolation p.T p.s (direction W) p.A p.z p.pos p.norm ATotal p.equalize var
  obtain ⟨d,f,first,reserve,tags⟩ := five_partition v vp ord
  have T (i) : (∑j : Fin (d i),v (f (.inr ⟨i,j⟩)))=p.T i := by
    rw [tags]; simp only [State.T,eB,eF]
  let P (l : Fin 3) (Q : Square 2) := Q.trace=1+p.z ∧
    Q 1 1=weakDiagonal p.s p.T (direction W) p.A l ∧ Q.det=minorValue p.s p.T p.A l
  let a := v 0
  let b := v 1
  let h := b/a
  let c := (2+starZ)/3
  let L := 1+(1+p.z)-(fixed p+(1+h)*saving p)/b
  have ab : b≤a := ord (by decide)
  have hpos : 0<h := div_pos (vp _) (vp _)
  have hh : h≤1 := (div_le_one (vp _)).mpr ab
  have bp : 0<b := vp _
  have starRange := star_holds
  norm_num [starI,Holds,Cover.val,S] at starRange
  have cp : 0<c := by dsimp [c];linarith only [starRange.1]
  have ccap : c≤1 := by dsimp [c];linarith only [starRange.2]
  have sv := physical_saving v vp ord p eA eB eF big
  change (1+h)*saving p<c*b*(3-y v 2) at sv
  have cg : fixed p≤b*(p.z-starZ) := by
    rw [fixed,max_eq_right (sub_nonneg.mpr p.floor)]
    exact mul_le_mul_of_nonneg_right big (sub_nonneg.mpr p.floor)
  have precise : c*y v 2<L := by
    dsimp only [L]
    apply lt_sub_iff_add_lt.mpr
    rw [add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ bp]
    have ceq : 3*c=2+starZ := by dsimp [c];ring
    nlinarith only [cg,sv,congrArg (fun z : ℝ => b*z) ceq]
  have mupper : p.u≤1/2 := by dsimp [State.u];nlinarith only [sq_nonneg p.A,sq_nonneg p.B,sq_nonneg p.F]
  have sv0 : 0<saving p := by
    unfold saving;apply div_pos (mul_pos (by linarith only [starRange.1]) (by linarith only [mupper])) (by norm_num)
  have yf : y v 2<3 := by
    by_contra! bad
    have neg := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg cp.le bp.le) (sub_nonpos.mpr bad)
    linarith only [sv,neg,mul_pos (show 0<1+h by linarith only [hpos]) sv0]
  have yp := universal_y_positive (by decide : 2<5) v vp
  have rep : c*y v 2<b+(∑i : Fin 3,if 2 ≤ i.val then v (i.natAdd 2) else 0) := by
    have non := sum_nonneg (s:=(univ : Finset (Fin 3))) (fun i _ => show 0≤(if 2 ≤ i.val then v (i.natAdd 2) else 0) by split <;> first | exact (vp _).le | exact le_rfl)
    have upper := mul_le_mul_of_nonneg_right ccap yp.le
    change 21≤b at big
    linarith only [big,non,upper,yf]
  let hd := (Fin.castAddEmb 3 : Fin 2 ↪ Fin 5)
  have mem (j : Fin 5) : j∈matchedPositions hd ↔ j.val<2 := mem_initial_heads _ _
  have cap (j : Fin 5) (nj : j∉matchedPositions hd) : v j≤p.A := by
    rw [eA];apply ord;exact le_of_not_gt (fun lt => nj ((mem _).2 lt))
  have tailmass : (∑j,if j∈matchedPositions hd then 0 else v j)=1 := by
    simp_rw [mem]
    rw [show (univ : Finset (Fin 5))={0,1,2,3,4} by decide]
    simpa [sum_insert,add_assoc] using mass
  have head (j : Fin 2) : b≤v (j.castAdd 3) := ord (by change j.val≤1;omega)
  have core (l : Fin 3) := inter l
  have hc := prescribed_physical_comparisons (m:=3) d f first v vp ord p.A b (reserve.trans eA.symm)
    bp head cap tailmass P V vorth (fun l => by simpa only [T,P] using core l) L (fun l Q qp qpr => by
      obtain ⟨tr,diag,det⟩ := qpr
      have bound := checks l Q qp tr diag det h hpos.le hh
      have upper := correction_upper Q a b p.A (vp _) bp p.ap.le qp
      dsimp only at upper
      have hg : (Q.trace+p.A)*(b/a*Q.trace+(1-b/a)*Q 1 1)-(1+b/a)*Q.det=gamma p (Q 1 1) Q.det h := by rw [tr];rfl
      rw [hg] at upper
      have step := upper.trans bound
      have D : diagonal (fun j : Fin 2 => v (j.castAdd 3))=diagonal ![a,b] := by congr 1;funext j;fin_cases j <;> rfl
      rw [D,tr]
      dsimp only [L]
      exact sub_le_sub_left ((le_div_iff₀ bp).mpr ((mul_comm _ _).trans_le step)) _)
  have strict := (lt_div_iff₀ yp).mpr ((lt_min rep precise).trans_le hc)
  change c<rho v 2 at strict
  convert strict using 1
  dsimp [c,starZ]
  ring

end
end VolumePaper.PairEnd.FiveWeak
