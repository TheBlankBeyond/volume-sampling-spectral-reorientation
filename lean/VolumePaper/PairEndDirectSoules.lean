import VolumePaper.PairEndDirectSoulesLayout
import VolumePaper.PairEndDirectSoulesMoments
import VolumePaper.PairEndDirectSoulesAngle
import VolumePaper.PairEndDirectMidpoint

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The strengthened binary Soules merit for the actual normalized spectrum,
with every allowable physical pair protected by the same orientation. -/
theorem physical_soules_merit {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑j : Fin (m+1),v (j.natAdd 2))=1) :
    let a := v ((0 : Fin 2).castAdd (m+1))
    let b := v ((1 : Fin 2).castAdd (m+1))
    let A := v ((0 : Fin (m+1)).natAdd 2)
    let δ := 2*b*(1+2*b)/((1+2*b)^2-A^2)
    1+(a-A)/(2*a+1)+a/(a+1+b)*(b-A)*(1-δ)≤x v 2 := by
  let k := (0 : Fin 2).castAdd (m+1)
  let l := (1 : Fin 2).castAdd (m+1)
  let a := v k
  let b := v l
  let A := v ((0 : Fin (m+1)).natAdd 2)
  let δ := 2*b*(1+2*b)/((1+2*b)^2-A^2)
  let aux := fun q => if q=k then b else v q
  let w := fun q => if q=k then 0 else v q
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have ba : b≤a := order (by change (0:ℕ)≤1;decide)
  have ab : A≤b := order (by change (1:ℕ)≤2+0;decide)
  have a1 : A≤1 := (single_le_sum (s:=univ) (fun j _ => (vp (j.natAdd 2)).le) (mem_univ 0)).trans_eq mass
  have wpos q : 0≤w q := by dsimp [w];split <;> first | exact le_rfl | exact (vp _).le
  have lk : l≠k := by intro e;have x:=congrArg Fin.val e;change 1=0 at x;omega
  have wl : w l=b := if_neg lk
  have cap (q) (neq : q≠l) : w q≤A := by
    by_cases eq : q=k
    · simp only [w,if_pos eq];exact Ap.le
    · rw [show w q=v q from if_neg eq]
      apply order
      change 2+0≤q.val
      by_contra! bad
      rcases (by omega : q.val=0 ∨ q.val=1) with h|h
      · exact eq (Fin.ext h)
      · exact neq (Fin.ext h)
  have sum : (∑j,v j)=a+b+1 := by rw [Fin.sum_univ_add,Fin.sum_univ_two,mass]
  obtain ⟨O,label,s,t,ho,sp,tp,norm,bal,pos,nn,di,cross,ratio⟩ := physical_soules_layout v vp order mass
  change (∀i,0<O i k) at pos
  change (∀i,orientation aux O i i=(1+2*b)*(O i k)^2) at di
  change (∀i j,0≤orientation aux O i j) at nn
  change (∀i j,label i≠label j → orientation aux O i j=0) at cross
  change (∀i,O i l/O i k=if label i=0 then t/s else -s/t) at ratio
  obtain ⟨δp,δ1,angle⟩ := soules_contrast_angle bp Ap.le a1 sp tp norm bal
  apply x_lower_of_orientation (by omega) v vp O ho
  intro I card
  let e := (finCongr card.symm).trans I.equivFin.symm
  let i := (e 0).val
  let j := (e 1).val
  have ij : i≠j := fun h => (by decide : (0:Fin 2)≠1) (e.injective (Subtype.ext h))
  let L := fun q z => O q z/O q k
  let mid := fun z => (L i z+L j z)/2
  let dif := fun z => (L i z-L j z)/2
  let Z := orientation aux O i j/(O i k*O j k)-b
  let H := (1+b+Z)/2
  let Q := (1+b-Z)/2
  have squared q : (∑z,w z*(L q z)^2)=1+b := by
    have d := normalized_tail_dot v O k b pos q q
    change (∑z,w z*L q z*L q z)=orientation aux O q q/(O q k*O q k)-b at d
    simp only [mul_assoc,←pow_two,di] at d
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (pos q).ne')] at d
    linarith only [d]
  have pair := normalized_tail_dot v O k b pos i j
  change (∑z,w z*L i z*L j z)=Z at pair
  obtain ⟨mm,dd,md⟩ := equal_norm_pair_moments w (L i) (L j) (1+b) Z (squared _) (squared _) pair
  change (∑z,w z*(mid z)^2)=H at mm
  change (∑z,w z*(dif z)^2)=Q at dd
  change (∑z,w z*mid z*dif z)=0 at md
  have half : 1/2≤H := by dsimp [H,Z];linarith only [div_nonneg (nn i j) (mul_pos (pos i) (pos j)).le]
  have hp : 0<H := by linarith
  obtain ⟨z,zk,zn⟩ := normalized_rows_separate O ho k pos i j ij
  have qpos : 0<Q := by
    rw [←dd]
    have sep : dif z≠0 := by intro ez;change (L i z-L j z)/2=0 at ez;apply zn;change L i z=L j z;linarith
    have low := single_le_sum (s:=univ) (fun a _ => mul_nonneg (wpos a) (sq_nonneg (dif a))) (mem_univ z)
    exact (mul_pos (show 0<w z by rw [show w z=v z from if_neg zk];exact vp _) (sq_pos_of_ne_zero sep)).trans_le low
  have upper : H≤1+b := by dsimp [Q] at qpos;dsimp [H];linarith only [qpos]
  have angle' : b*(dif l)^2/Q≤δ := by
    by_cases same : label i=label j
    · have dz : dif l=0 := by dsimp [dif,L];rw [ratio i,ratio j,same,sub_self,zero_div]
      simpa [dz] using δp
    · have z0 : Z= -b := by simp [Z,cross i j same]
      have q0 : Q=(1+2*b)/2 := by dsimp [Q];rw [z0];ring
      have sign : (dif l)^2=((t/s+s/t)/2)^2 := by
        dsimp [dif,L];rw [ratio i,ratio j]
        by_cases ip : label i=0 <;> by_cases jp : label j=0 <;> simp only [ip,jp,if_true,if_false]
        · exact False.elim (same (ip.trans jp.symm))
        · ring
        · ring
        · have iv := (label i).isLt;have jv := (label j).isLt
          have ni : (label i).val≠0 := fun h => ip (Fin.ext h)
          have nj : (label j).val≠0 := fun h => jp (Fin.ext h)
          exact False.elim (same (Fin.ext (by omega)))
      rw [sign,q0];exact angle
  obtain ⟨ray,both⟩ := binary_rayleigh_bounds w mid dif wpos l A H Q hp qpos (wl ▸ ab) cap mm dd md
  rw [wl] at ray both
  let E := (∑j,(w j)^2*(dif j)^2)/Q
  let F := (∑j,(w j)^2*(mid j)^2)/H
  have ea : E≤A+(b-A)*δ := ray.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left angle' (sub_nonneg.mpr ab)))
  have mk : mid k=1 := by simp [mid,L,(pos i).ne',(pos j).ne']
  have dk : dif k=0 := by simp [dif,L,(pos i).ne',(pos j).ne']
  have shift (f : Fin (2+(m+1)) → ℝ) : (∑z,v z*f z)=v k*f k+∑z,w z*f z := by
    have term z : v z*f z=(if k=z then v k*f k else 0)+w z*f z := by
      by_cases e : k=z <;> first | subst z;simp [w] | simp [w,e,Ne.symm e]
    rw [sum_congr rfl (fun z _ => term z),sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)]
  have vmm : (∑z,v z*(mid z)^2)=v k+H := by rw [shift,mk,one_pow,mul_one,mm]
  have vdd : (∑z,v z*(dif z)^2)=Q := by rw [shift,dk,zero_pow (by decide),mul_zero,zero_add,dd]
  have vmd : (∑z,v z*mid z*dif z)=0 := by simp_rw [mul_assoc];rw [shift,dk,mul_zero,mul_zero,zero_add];simpa only [mul_assoc] using md
  have rows0 z : O (e 0) z=O i k*(mid z+dif z) := calc
    _ = O i k*L i z := by change O i z=O i k*(O i z/O i k);field_simp [(pos i).ne']
    _ = _ := by dsimp only [mid,dif];ring
  have rows1 z : O (e 1) z=O j k*(mid z-dif z) := calc
    _ = O j k*L j z := by change O j z=O j k*(O j z/O j k);field_simp [(pos j).ne']
    _ = _ := by dsimp only [mid,dif];ring
  have pay := midpoint_pair_residual v vp O ho I e k mid dif (O i k) (O j k) H Q
    (pos i).ne' (pos j).ne' hp qpos mk dk rows0 rows1 vmm vdd vmd
  change residual (orientation v O) I=(∑j,v j)-((a^2+∑z,(w z)^2*(mid z)^2)/(a+H)+E) at pay
  have Fmul : F*H=∑z,(w z)^2*(mid z)^2 := div_mul_cancel₀ _ hp.ne'
  rw [sum,←Fmul,add_comm _ E] at pay
  exact soules_rayleigh_merit ap ba ab half upper δ1 ea both pay

end
end VolumePaper.PairEnd

