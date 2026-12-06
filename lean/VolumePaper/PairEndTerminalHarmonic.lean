import VolumePaper.PairEndDirectLoads

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

private theorem three_variance_scalar (x y z B : ℝ) (B0 : 0≤B)
    (xy : |x-y|≤B) (xz : |x-z|≤B) (yz : |y-z|≤B) :
    (x-y)^2+(x-z)^2+(y-z)^2≤2*B^2 := by
  have aux (a b c : ℝ) (ab : a≤b) (bc : b≤c) (ac : c-a≤B) :
      (a-b)^2+(a-c)^2+(b-c)^2≤2*B^2 := by
    have e := pow_le_pow_left₀ (sub_nonneg.mpr (ab.trans bc)) ac 2
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr bc)]
  obtain ⟨xy0,xy1⟩ := abs_le.mp xy
  obtain ⟨xz0,xz1⟩ := abs_le.mp xz
  obtain ⟨yz0,yz1⟩ := abs_le.mp yz
  rcases le_total x y with hxy|hyx
  · rcases le_total y z with hyz|hzy
    · exact aux x y z hxy hyz (by linarith only [xz0])
    · rcases le_total x z with hxz|hzx
      · nlinarith only [aux x z y hxz hzy (by linarith only [xy0])]
      · nlinarith only [aux z x y hzx hxy yz1]
  · rcases le_total x z with hxz|hzx
    · nlinarith only [aux y x z hyx hxz (by linarith only [yz0])]
    · rcases le_total y z with hyz|hzy
      · nlinarith only [aux y z x hyz hzx xy1]
      · nlinarith only [aux z y x hzy hyx xz1]

/-- Three actual cyclic loads lose at most 2A²/3 against their arithmetic
mean in the positive root equation. -/
theorem three_load_harmonic_sharp (Y : Fin 3→ℝ) (A z : ℝ)
    (range : ∀i,1/3≤Y i ∧ Y i≤1) (spread : ∀ i j,Y i≤Y j+A)
    (A0 : 0≤A) (zp : 0<z) (mass : (∑i,Y i)=1+2*A)
    (root : ∑i,Y i/(z+2*Y i)=1) :
    1/3+2*A/3-2*A^2/3≤z := by
  let M := (1+2*A)/3
  let H := 3/(∑i,(Y i)⁻¹)
  have yp (i) : 0<Y i := by linarith only [(range i).1]
  have mp : 0<M := by dsimp [M]; linarith only [A0]
  have Dp : 0<∑i,(Y i)⁻¹ := sum_pos (fun i _ => inv_pos.mpr (yp i)) univ_nonempty
  have hp : 0<H := div_pos (by norm_num) Dp
  have he : H*(∑i,(Y i)⁻¹)=3 := div_mul_cancel₀ _ Dp.ne'
  have me : (∑i,Y i)=3*M := by dsimp [M]; linarith only [mass]
  have vote (i : Fin 3) : 4/9-H/(9*Y i)≤Y i/(H+2*Y i) := by
    have den : 0<H+2*Y i := by linarith only [hp,yp i]
    apply (le_div_iff₀ den).mpr
    have p : 0<9*Y i := by linarith only [yp i]
    have dif : Y i-(4/9-H/(9*Y i))*(H+2*Y i)=(Y i-H)^2/(9*Y i) := by
      field_simp [(yp i).ne']
      ring
    exact sub_nonneg.mp (dif ▸ div_nonneg (sq_nonneg _) p.le)
  have sumvote : 1≤∑i,Y i/(H+2*Y i) := by
    have L := sum_le_sum (s:=univ) (fun i _ => vote i)
    simp_rw [show ∀ i,H/(9*Y i)=(H/9)*(Y i)⁻¹ by intro i; rw [div_eq_mul_inv, mul_inv]; ring] at L
    rw [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at L
    nlinarith only [L,he]
  have Hz : H≤z := by
    by_contra! no
    have e (i : Fin 3) : Y i/(H+2*Y i)<Y i/(z+2*Y i) :=
      div_lt_div_of_pos_left (yp i) (by linarith only [zp,yp i]) (by linarith only [no])
    have C := sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin 3))) univ_nonempty (fun i _ => e i)
    linarith only [sumvote,C,root]
  let W := ∑i,(Y i-M)^2*(Y i)⁻¹
  have We : W=M^2*(∑i,(Y i)⁻¹)-3*M := by
    calc
      W = ∑i,(Y i-2*M+M^2*(Y i)⁻¹) := sum_congr rfl (fun i _ => by
        field_simp [(yp i).ne']; ring)
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,me,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        simp only [←mul_sum]
        ring
  have W0 : 0≤W := sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (yp i).le))
  have gapEq : H*W=3*M*(M-H) := by
    rw [We]
    nlinarith only [congrArg ((M^2)*·) he]
  have HM : H≤M := by
    have gn : 0≤3*M*(M-H) := gapEq ▸ mul_nonneg hp.le W0
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right gn (by positivity))
  have Wb : W≤3*(∑i,(Y i-M)^2) := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left
        (show (Y i)⁻¹≤3 by
          rw [←one_div]
          exact (div_le_iff₀ (yp i)).mpr (by linarith only [(range i).1])) (sq_nonneg _))
  have ab (i j) : |Y i-Y j|≤A := abs_le.mpr ⟨by linarith only [spread j i],by linarith only [spread i j]⟩
  have Vb : (∑i,(Y i-M)^2)≤2*A^2/3 := by
    have e := three_variance_scalar (Y 0) (Y 1) (Y 2) A A0 (ab 0 1) (ab 0 2) (ab 1 2)
    rw [Fin.sum_univ_three] at me ⊢
    nlinarith only [e,congrArg (M*·) me,congrArg (fun q : ℝ => q^2) me]
  have gap : M-H≤2*A^2/3 := by
    have WH := mul_le_mul_of_nonneg_right HM W0
    have v := mul_le_mul_of_nonneg_left (Wb.trans (show 3*(∑i,(Y i-M)^2)≤2*A^2 by
      linarith only [Vb])) mp.le
    have E : 3*M*(M-H)≤3*M*(2*A^2/3) := by nlinarith only [WH,v,gapEq]
    exact le_of_mul_le_mul_left E (by positivity)
  dsimp [M] at gap
  linarith only [gap,Hz]

#print axioms three_load_harmonic_sharp
end
end VolumePaper.PairEnd
