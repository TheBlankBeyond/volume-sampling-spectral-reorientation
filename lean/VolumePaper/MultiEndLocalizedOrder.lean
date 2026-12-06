import VolumePaper.MultiEndLocalizedFrame
import VolumePaper.MultiEndRankMonotone

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

private theorem balanced_design_from_frame {t : ℕ} (ht : 0<t) {Y : ℝ}
    (frame : B (t+t) t≤t*Y) : beta t≤16*Y := by
  have tp : 0<(t:ℝ) := by exact_mod_cast ht
  have rd := (design_round (by omega : t<t+t)).1
  push_cast at rd
  have sq := Real.sq_sqrt tp.le
  have sq' := Real.sq_sqrt (show 0≤(t:ℝ)+t by positivity)
  have gap : Real.sqrt (t:ℝ)/4≤Real.sqrt ((t:ℝ)+t)-Real.sqrt t := by
    by_contra! no
    have mul := mul_pos (show 0<5*Real.sqrt (t:ℝ)/4-Real.sqrt ((t:ℝ)+t) by linarith)
      (show 0<5*Real.sqrt (t:ℝ)/4+Real.sqrt ((t:ℝ)+t) by positivity)
    nlinarith only [mul,sq,sq',tp]
  have betaPos : 0≤beta t := by
    apply Real.sSup_nonneg
    rintro _ ⟨n,p,V,_,rfl⟩
    exact VolumePaper.Ridge.basisCost_nonneg V
  have lower := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) gap 2) betaPos
  have chain := lower.trans (rd.trans frame)
  rw [div_pow,sq] at chain
  apply le_of_mul_le_mul_left (a:=(t:ℝ)) _ tp
  nlinarith only [chain]

/-- With the actual normalized head and tail localization bounds (M5),
the multilevel converse follows uniformly over both physical dimensions.
The rank fraction and constants depend only on the three indicated
bounds. No protected orientation or square basis is assumed. -/
theorem localized_converse_order (A M Q : ℝ) (hA : 0<A) (hM : 0<M) (hQ : 0<Q) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ b₀ : ℕ,∀ k m : ℕ,∀ b≥b₀,b=min k m →
    ∀v : Fin (k+m) → ℝ,(∀i,0<v i) → Antitone v →
    1≤(∑j : Fin m,v (j.natAdd k)) →
    (∑i : Fin k,1/(1+v (i.castAdd m)))≤M →
    (∀j : Fin m,j.val<b → v (j.natAdd k)≤Q/Real.sqrt ((b:ℝ)*(j.val+1:ℕ))) →
    x v k≤A*((k:ℝ)+1)/Real.sqrt b → beta ⌊c*b⌋₊ ≤ C*Real.sqrt b := by
  classical
  obtain ⟨g,largeG⟩ := exists_nat_gt (2*M)
  have hg : 0<g := by exact_mod_cast (show (0:ℝ)<g by linarith)
  obtain ⟨D,largeD⟩ := exists_nat_gt (2+(16*Q)^2)
  have hd : 2≤D := by exact_mod_cast (show (2:ℝ)≤D by nlinarith only [largeD,sq_nonneg (16*Q)])
  let P := D*g
  have pp : 0<P := Nat.mul_pos (by omega) hg
  have pp' : 0<(P:ℝ) := by exact_mod_cast pp
  obtain ⟨K,large⟩ := exists_nat_gt (8*M+(192*A*M)^2+1)
  refine ⟨(P:ℝ)⁻¹,24576*g*A,inv_pos.mpr pp',by positivity,max P K,?_⟩
  intro k m b cut eq v hv hs mass head tail budget
  let t := b/P
  let s := t*g
  let H := A*((k:ℝ)+1)/Real.sqrt b
  have bk : b≤k := eq ▸ min_le_left _ _
  have bm : b≤m := eq ▸ min_le_right _ _
  have tpos : 0<t := Nat.div_pos (by omega) pp
  have sp : 0<s := Nat.mul_pos tpos hg
  have count : D*s≤b := by
    have div := Nat.div_mul_le_self b P
    convert div using 1 <;> simp [s,t,P,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have tiny : 2*s≤b := (Nat.mul_le_mul_right s hd).trans count
  have br : 0<(b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have kr : 1≤(k:ℝ) := by exact_mod_cast (by omega : 1≤k)
  have kp : 0<(k:ℝ) := by linarith
  have bs := Real.sqrt_pos.mpr br
  have sq := Real.sq_sqrt br.le
  have high : (K:ℝ)≤b := by exact_mod_cast (show K≤b by omega)
  have big : 8*M<(k:ℝ) := by
    have cast : (b:ℝ)≤k := by exact_mod_cast bk
    nlinarith only [large,high,cast,sq_nonneg (192*A*M)]
  have limit : 192*A*M<Real.sqrt b := by
    by_contra! neg
    have e := pow_le_pow_left₀ bs.le neg 2
    nlinarith only [e,sq,large,high,hM]
  have strong : H<(k:ℝ)/(96*M) := by
    apply (div_lt_div_iff₀ bs (by positivity)).mpr
    have mult := mul_lt_mul_of_pos_right limit kp
    have aux := mul_le_mul_of_nonneg_left kr (show 0≤96*A*M by positivity)
    nlinarith only [mult,aux]
  let z := extendedTail (fun j : Fin m => v (j.natAdd k))
  have ant : Antitone z := extended_tail_antitone _ (fun _ => (hv _).le)
    (fun i j le => hs (show i.natAdd k≤j.natAdd k by change k+i.val≤k+j.val; omega))
  have quant (j : ℕ) (hj : j<s) : z j≤Q/Real.sqrt ((b:ℝ)*(j+1:ℕ)) := by
    have jm : j<m := by omega
    exact (show z j=v ((⟨j,jm⟩ : Fin m).natAdd k) from dif_pos jm).le.trans (tail ⟨j,jm⟩ (by change j<b; omega))
  have prefixSmall : (∑j∈range s,z j)≤1/8 := by
    have pre := (prefix_and_window (n:=0) (by exact_mod_cast br : 0<b) hQ.le z ant quant).1
    apply pre.trans
    apply (div_le_div_iff₀ bs (by norm_num : (0:ℝ)<8)).mpr
    have nat : (D:ℝ)*s≤b := by exact_mod_cast count
    have major := mul_le_mul_of_nonneg_right (show (16*Q)^2≤D by linarith) (Nat.cast_nonneg s)
    have ss := Real.sq_sqrt (Nat.cast_nonneg s)
    have fact : (16*Q*Real.sqrt s)^2≤(Real.sqrt b)^2 := by
      rw [mul_pow,ss,sq]
      exact major.trans nat
    have fin := le_of_sq_le_sq fact bs.le
    linarith only [fin]
  have Bnd := localized_frame_bound eq hg tpos tiny v hv hs hM big largeG head budget strong mass prefixSmall
  have balance : (b:ℝ)*H=A*(k+1)*Real.sqrt b := by
    dsimp [H]
    field_simp
    nlinarith only [sq,congrArg (fun x : ℝ => A*((k:ℝ)+1)*x) sq]
  have rate : B (t+t) t ≤ t*(1536*g*A*Real.sqrt b) := by
    apply Bnd.trans
    apply (div_le_iff₀ kp).mpr
    rw [show 384*(((t+t)*g:ℕ):ℝ)*b*H=384*(((t+t)*g:ℕ):ℝ)*((b:ℝ)*H) by ring,balance]
    push_cast
    have h := mul_le_mul_of_nonneg_right kr (show 0≤768*(t:ℝ)*g*A*Real.sqrt b by positivity)
    nlinarith only [h]
  have bta := balanced_design_from_frame tpos rate
  rw [inv_mul_eq_div]
  have below : ⌊(b:ℝ)/P⌋₊≤t := by
    apply (Nat.le_div_iff_mul_le pp).mpr
    exact_mod_cast (le_div_iff₀ pp').mp (Nat.floor_le (show 0≤(b:ℝ)/P by positivity))
  exact (design_rank_monotone below).trans (bta.trans_eq (by ring))

#print axioms localized_converse_order
end VolumePaper.MultiEnd
