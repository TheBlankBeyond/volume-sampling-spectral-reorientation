import VolumePaper.FixedEndTrialSeries
import VolumePaper.ExpansionCollision

namespace VolumePaper.FixedEnd
open Finset VolumeGeneral VolumePaper.Model VolumePaper.ExpansionCollision
noncomputable section

private theorem inverse_esp_negative (l : List ℝ) (i : ℤ) (hi : i<0) : esp l i=0 := by
  induction l generalizing i with
  | nil => simp [esp,ne_of_lt hi]
  | cons x l ih => simp [esp,ih i hi,ih (i-1) (by omega)]

private theorem inverse_head_product_esp (H T : List ℝ) (j : ℤ) :
    headProduct H (esp T) j=esp (H++T) j := by
  induction H generalizing j with
  | nil => rfl
  | cons u H ih => simp [headProduct,esp,ih]

private theorem elementary_collision_actual {q : ℕ} (w : Fin q→ℝ) (hw : ∀ i,0≤w i) (j : ℕ) :
    let S := ∑ i,w i
    let R := ∑ i,(w i)^2
    0≤S^(j+2)/((j+2).factorial:ℝ)-elementary w (j+2) ∧
    S^(j+2)/((j+2).factorial:ℝ)-elementary w (j+2)≤(R/2)*(S^j/(j.factorial:ℝ)) := by
  let S := ∑ i,w i
  let R := ∑ i,(w i)^2
  have s0 : 0≤S := sum_nonneg (fun i _ => hw i)
  have L := factorial_esp_le w hw (univ : Finset (Fin q)) (j+2)
  have pos : 0<((j+2).factorial:ℝ) := by positivity
  have hd : 0≤S^(j+2)/((j+2).factorial:ℝ)-elementary w (j+2) :=
    sub_nonneg.mpr ((le_div_iff₀ pos).mpr (by simpa [elementary,VolumePaper.Diffuse.espOn,mul_comm,S] using L))
  refine ⟨hd,?_⟩
  by_cases zp : S=0
  · have zero : ∀ i,w i=0 := fun i => le_antisymm
      ((single_le_sum (f:=w) (fun z _ => hw z) (mem_univ i)).trans_eq zp) (hw i)
    change S^(j+2)/((j+2).factorial:ℝ)-elementary w (j+2)≤(R/2)*(S^j/(j.factorial:ℝ))
    have r0 : R=0 := by simp [R,zero]
    rw [zp,r0,zero_pow (by omega : j+2≠0)]
    simp only [zero_div,zero_mul,zero_sub,neg_nonpos]
    exact sum_nonneg (fun I _ => prod_nonneg (fun z _ => hw z))
  · have sp : 0<S := lt_of_le_of_ne s0 (Ne.symm zp)
    let v i := w i/S
    have mass : ∑ i,v i=1 := by simp [v,←sum_div,S,sp.ne']
    have cert := (normalized_esp_collision v (fun i => div_nonneg (hw i) s0) univ mass (j+2)).2
    have coeff : VolumePaper.Diffuse.espOn v univ (j+2)=elementary w (j+2)/S^(j+2) := by
      simpa [VolumePaper.Diffuse.espOn,elementary,v,div_eq_mul_inv,mul_comm,inv_pow] using
        universal_elementary_scale w S⁻¹ (j+2)
    have quad : (∑ i,(v i)^2)=R/S^2 := by simp [v,R,div_pow,sum_div]
    rw [coeff,quad] at cert
    have fac : (j.factorial:ℝ)≠0 := by positivity
    have identity : ((j+2).factorial:ℝ)=((j:ℝ)+2)*(((j:ℝ)+1)*(j.factorial:ℝ)) := by
      simp only [show j+2=(j+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    have L := mul_le_mul_of_nonneg_right cert (show 0≤S^(j+2)/((j+2).factorial:ℝ) by positivity)
    have lhs : (1-((j+2).factorial:ℝ)*(elementary w (j+2)/S^(j+2)))*
        (S^(j+2)/((j+2).factorial:ℝ))=S^(j+2)/((j+2).factorial:ℝ)-elementary w (j+2) := by
      field_simp [pos.ne',sp.ne']
    have rhs : ((((j+2:ℕ):ℝ))*(((j+2:ℕ):ℝ)-1)/2*(R/S^2))*
        (S^(j+2)/((j+2).factorial:ℝ))=(R/2)*(S^j/(j.factorial:ℝ)) := by
      rw [identity,pow_add]
      push_cast
      field_simp [sp.ne',fac,show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity]
      <;> ring
    rw [lhs,rhs] at L
    exact L

private theorem poisson_phantom_gap (S δ : ℝ) (hS : 0≤S) (hδ : 0≤δ) (j : ℕ) :
    (S+δ)^(j+1)/((j+1).factorial:ℝ)-S^(j+1)/((j+1).factorial:ℝ) ≤
      δ*((S+δ)^j/(j.factorial:ℝ)) := by
  have pow : (S+δ)^(j+1)-S^(j+1)≤((j:ℝ)+1)*δ*(S+δ)^j := by
    induction j with
    | zero => simp
    | succ k h =>
      have sum : 0≤S+δ := add_nonneg hS hδ
      have m := mul_le_mul_of_nonneg_left h sum
      have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (by linarith : S≤S+δ) (k+1)) hδ
      have e : (S+δ)^(k+1+1)-S^(k+1+1)=
          (S+δ)*((S+δ)^(k+1)-S^(k+1))+δ*S^(k+1) := by
        rw [pow_succ,pow_succ]
        ring
      rw [e,show ((k+1:ℕ):ℝ)=k+1 by push_cast; rfl]
      rw [pow_succ (S+δ) k] at m le ⊢
      nlinarith only [m,le]
  rw [←sub_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  convert pow using 1
  field_simp

/-- Exact finite coefficient defect after splitting a far tail into diffuse
mass and adding a phantom mass δ. Both missing-occurrence contributions
are bounded with the original coefficients and exact factorials. -/
theorem inverse_dust_coefficient_defect {q : ℕ} (w : Fin q→ℝ) (hw : ∀ i,0≤w i)
    (δ : ℝ) (hδ : 0≤δ) (l : ℕ) :
    let s := (∑ i,w i)+δ
    let R := ∑ i,(w i)^2
    0≤poissonCoefficient s l-elementary w l ∧
    poissonCoefficient s l-elementary w l≤
      δ*poissonCoefficient s ((l:ℤ)-1)+(R/2)*poissonCoefficient s ((l:ℤ)-2) := by
  let S := ∑ i,w i
  let s := S+δ
  let R := ∑ i,(w i)^2
  have spp : 0≤s := add_nonneg (sum_nonneg fun i _ => hw i) hδ
  have sp : 0≤S := sum_nonneg (fun i _ => hw i)
  have dom : S≤s := le_add_of_nonneg_right hδ
  have pc (j : ℕ) : poissonCoefficient s (j:ℤ)=s^j/(j.factorial:ℝ) := by
    simp [poissonCoefficient]
  have pneg (j : ℤ) (hj : j<0) : poissonCoefficient s j=0 := by simp [poissonCoefficient,hj]
  have nonneg (j : ℕ) : 0≤poissonCoefficient s (j:ℤ)-elementary w j := by
    have base := factorial_esp_le w hw (univ : Finset (Fin q)) j
    rw [pc,sub_nonneg,le_div_iff₀ (by positivity)]
    have b : elementary w j*(j.factorial:ℝ)≤S^j := by
      simpa [elementary,VolumePaper.Diffuse.espOn,mul_comm,S] using base
    exact b.trans (pow_le_pow_left₀ sp dom _)
  change 0≤poissonCoefficient s (l:ℤ)-elementary w l ∧ _
  refine ⟨nonneg l,?_⟩
  cases l with
  | zero => norm_num [poissonCoefficient,elementary]
  | succ l => cases l with
    | zero =>
      rw [show ((0+1:ℕ):ℤ)-1=0 by norm_num,show ((0+1:ℕ):ℤ)-2= -1 by norm_num,
        pneg (-1) (by norm_num)]
      simp [poissonCoefficient,elementary,powersetCard_one,s,S]
    | succ j =>
      have pv : ((j+1+1:ℕ):ℤ)-1=((j+1:ℕ):ℤ) := by omega
      have ph : ((j+1+1:ℕ):ℤ)-2=(j:ℤ) := by omega
      rw [pv,ph,pc,pc,pc]
      have delta := poisson_phantom_gap S δ sp hδ (j+1)
      have coll := (elementary_collision_actual w hw j).2
      have z := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ sp dom j) (by positivity : 0≤(j.factorial:ℝ)))
        (by dsimp only [R]; positivity : 0≤R/2)
      change s^(j+2)/((j+2).factorial:ℝ)-elementary w (j+2) ≤
        δ*(s^(j+1)/((j+1).factorial:ℝ))+R/2*(s^j/(j.factorial:ℝ))
      linarith only [delta,coll,z]

#print axioms inverse_dust_coefficient_defect

/-- The defect bound survives adjoining any nonnegative head, with the
same coefficients on the two penultimate virtual degrees. -/
theorem inverse_head_dust_coefficient_defect {q : ℕ} (w : Fin q → ℝ) (hw : ∀ i,0≤w i)
    (δ : ℝ) (hδ : 0≤δ) (H : List ℝ) (hh : ∀ x ∈ H,0≤x) (j : ℤ) :
    let s := (∑ i,w i)+δ
    let R := ∑ i,(w i)^2
    let D i := headProduct H (poissonCoefficient s) i
    let E i := VolumeGeneral.esp (H++List.ofFn w) i
    0≤D j-E j ∧ D j-E j≤δ*D (j-1)+(R/2)*D (j-2) := by
  let s := (∑ i,w i)+δ
  let R := ∑ i,(w i)^2
  induction H generalizing j with
  | nil =>
    by_cases h : j<0
    · simp [headProduct,poissonCoefficient,h,inverse_esp_negative,
        show j-1<0 by omega,show j-2<0 by omega]
    · obtain ⟨k,rfl⟩ : ∃ k : ℕ,j=(k:ℤ) := ⟨j.toNat,(Int.toNat_of_nonneg (le_of_not_gt h)).symm⟩
      simpa only [headProduct,List.nil_append,universal_esp_ofFn] using inverse_dust_coefficient_defect w hw δ hδ k
  | cons a H ih =>
    have ap : 0≤a := hh a (by simp)
    have rest x (hx : x∈H) : 0≤x := hh x (by simp [hx])
    have b := ih rest j
    have c := ih rest (j-1)
    simp only [headProduct,List.cons_append,VolumeGeneral.esp] at *
    constructor
    · nlinarith only [b.1,mul_nonneg ap c.1]
    · rw [show j-1-1=j-2 by omega] at c ⊢
      rw [show j-1-2=j-2-1 by omega] at c
      nlinarith only [b.2,mul_le_mul_of_nonneg_left c.2 ap]

#print axioms inverse_head_dust_coefficient_defect

/-- Increasing the diffuse replacement mass preserves the adjacent
quotient comparison, even when the actual tail has zero total mass. -/
theorem inverse_dust_adjacent_dominates {q : ℕ} (w : Fin q → ℝ) (hw : ∀ i,0≤w i)
    (s : ℝ) (hs : 0<s) (mass : (∑ i,w i)≤s)
    (H : List ℝ) (hh : ∀ u ∈ H,0≤u) (k : ℕ) :
    esp (H++List.ofFn w) (k+1)*headProduct H (poissonCoefficient s) k ≤
      esp (H++List.ofFn w) k*headProduct H (poissonCoefficient s) (k+1) := by
  let E (j : ℕ) := elementary w j
  let P (j : ℕ) := s^j/(j.factorial:ℝ)
  have pp j : 0<P j := div_pos (pow_pos hs _) (by positivity)
  have count (j : ℕ) : ((j:ℝ)+1)*E (j+1)≤s*E j := by
    have j0 : 0≤E j := sum_nonneg (fun I _ => prod_nonneg (fun i _ => hw i))
    have h : ((j:ℝ)+1)*E (j+1)≤(∑ i,w i)*E j := by
      exact VolumePaper.Diffuse.esp_count w hw univ j
    exact h.trans (mul_le_mul_of_nonneg_right mass j0)
  have ratio (j : ℕ) : E (j+1)/P (j+1)≤E j/P j := by
    apply (div_le_div_iff₀ (pp _) (pp _)).mpr
    have fac : (0:ℝ)<j.factorial := by positivity
    have fac1 : (0:ℝ)<j+1 := by positivity
    dsimp [P]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
    nlinarith only [count j]
  have all : Antitone (fun j => E j/P j) := antitone_nat_of_succ_le ratio
  have base (i j : ℤ) (ord : i≤j) :
      esp (List.ofFn w) j*poissonCoefficient s i≤esp (List.ofFn w) i*poissonCoefficient s j := by
    by_cases neg : i<0
    · simp [poissonCoefficient,neg,inverse_esp_negative _ i neg]
    obtain ⟨a,rfl⟩ : ∃ a : ℕ,i=(a:ℤ) := ⟨i.toNat,(Int.toNat_of_nonneg (le_of_not_gt neg)).symm⟩
    obtain ⟨b,rfl⟩ : ∃ b : ℕ,j=(b:ℤ) := ⟨j.toNat,(Int.toNat_of_nonneg (by omega)).symm⟩
    simp only [universal_esp_ofFn,poissonCoefficient,not_lt.mpr (Int.natCast_nonneg a),
      not_lt.mpr (Int.natCast_nonneg b),if_false,Int.toNat_natCast]
    exact (div_le_div_iff₀ (pp b) (pp a)).mp (all (by exact_mod_cast ord))
  simpa only [inverse_head_product_esp] using headProduct_order H hh _ _ base (k:ℤ) (k+1) (by omega)

#print axioms inverse_dust_adjacent_dominates

end
end VolumePaper.FixedEnd
