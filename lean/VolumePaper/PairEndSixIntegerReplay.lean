import VolumePaper.PairEndSixRowSymmetry

namespace VolumePaper.PairEnd.SixExplicitCore
open Finset Matrix VolumePaper.Model
open scoped BigOperators

private def rawCorner (B : FiveSpectral.Box) : Fin 6→ℤ :=
  let H := B.h.hi
  let S := FiveSpectral.S
  ![B.b.lo*S,B.b.lo*H,B.a.lo*H,B.j.lo*H,B.f.lo*H,
    max 0 (S-B.a.hi-B.j.hi-B.f.hi)*H]

private def commonDen (B : FiveSpectral.Box) : ℤ := FiveSpectral.S*B.h.hi

private def pairRawCorner (B : FiveSpectral.Box) (i j : Fin 6) (z : Fin 6) : ℤ :=
  if i.val%3=j.val%3 ∧ z.val=3+i.val%3 then commonDen B else rawCorner B z

private def weightedMinor (Z : Matrix (Fin 6) (Fin 6) ℤ)
    (i j a b : Fin 6) : ℤ :=
  (Z i a*Z j b-Z i b*Z j a)^2 *
    ∏j∈univ.erase a |>.erase b,columnSquareNorm Z j

private theorem minor_scaled (Z : Matrix (Fin 6) (Fin 6) ℤ)
    (N : ∀j,0<columnSquareNorm Z j) (i j a b : Fin 6) :
    let D : ℚ := ∏z,(columnSquareNorm Z z:ℚ)
    (weightedMinor Z i j a b:ℚ)=D*integralMinorWeight Z i j a b := by
  intro D
  by_cases ab : a=b
  · subst b
    simp [weightedMinor,integralMinorWeight]
  · have aa : a∈(univ : Finset (Fin 6)) := mem_univ _
    have bb : b∈(univ.erase a : Finset (Fin 6)) := mem_erase.mpr ⟨Ne.symm ab,mem_univ _⟩
    let f (z : Fin 6) : ℚ := columnSquareNorm Z z
    have prod : D=(∏z∈univ.erase a |>.erase b,f z)*f b*f a := by
      dsimp only [D,f]
      rw [prod_erase_mul _ _ bb,prod_erase_mul _ _ aa]
    have p (z) : (columnSquareNorm Z z:ℚ)≠0 := by
      exact_mod_cast (N z).ne'
    unfold weightedMinor integralMinorWeight
    push_cast
    dsimp only [f] at prod
    rw [prod]
    field_simp [p]
    <;> ring

private theorem rawCorner_scaled (B : FiveSpectral.Box) (H : 0<B.h.hi) (j : Fin 6) :
    (rawCorner B j:ℚ)=(commonDen B:ℚ)*lower B j := by
  have hp : (B.h.hi:ℚ)≠0 := by exact_mod_cast H.ne'
  have sp : (FiveSpectral.S:ℚ)≠0 := by norm_num [FiveSpectral.S]
  fin_cases j <;> simp [rawCorner,commonDen,lower,FiveSpectral.q,Fin.isValue]
  · field_simp [hp,sp] <;> ring
  · field_simp [sp] <;> ring
  · field_simp [sp] <;> ring
  · field_simp [sp] <;> ring
  · field_simp [sp] <;> ring
  · have eq :
        (FiveSpectral.S:ℚ)*max 0 (1-B.a.hi/(FiveSpectral.S:ℚ)-B.j.hi/(FiveSpectral.S:ℚ)-
          B.f.hi/(FiveSpectral.S:ℚ)) =
        max 0 ((FiveSpectral.S:ℚ)-B.a.hi-B.j.hi-B.f.hi) := by
      rw [mul_max_of_nonneg _ _ (by norm_num [FiveSpectral.S] : (0:ℚ)≤FiveSpectral.S),mul_zero]
      congr 1
      field_simp [sp]
      <;> ring
    rw [←eq]
    ring

private theorem pairRawCorner_scaled (B : FiveSpectral.Box) (H : 0<B.h.hi) (i j a : Fin 6) :
    (pairRawCorner B i j a:ℚ)=(commonDen B:ℚ)*pairCorner (lower B) i j a := by
  by_cases s : i.val%3=j.val%3
  · let p : Fin 6 := ⟨3+i.val%3,by omega⟩
    by_cases z : a=p
    · have e : a.val=3+i.val%3 := congrArg Fin.val z
      unfold pairRawCorner pairCorner
      rw [if_pos ⟨s,e⟩,if_pos s]
      change (commonDen B:ℚ)=_*Function.update (lower B) p 1 a
      subst a
      rw [Function.update_self,mul_one]
    · have e : a.val≠3+i.val%3 := fun h=>z (Fin.ext h)
      unfold pairRawCorner pairCorner
      rw [if_neg (fun h=>e h.2),if_pos s]
      change (rawCorner B a:ℚ)=_*Function.update (lower B) p 1 a
      rw [Function.update_of_ne z,rawCorner_scaled B H]
  · simp [pairRawCorner,pairCorner,s,rawCorner_scaled B H]

private def upperTriangle (f : Fin 6→Fin 6→ℤ) : ℤ :=
  ∑i,∑j ∈ (univ : Finset (Fin 6)).filter (i < ·),f i j

private theorem doubled_upperTriangle (f : Fin 6→Fin 6→ℤ)
    (s : ∀i j,f i j=f j i) (d : ∀i,f i i=0) :
    (∑i,∑j,f i j)=2*upperTriangle f := by
  classical
  have L : (∑i,∑j,if j < i then f i j else 0)=upperTriangle f := by
    rw [Finset.sum_comm]
    unfold upperTriangle
    simp only [Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [s j i]
  have E (i j) : f i j=(if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simp [lt,not_lt_of_gt lt]
    · subst j
      simp [d i]
    · simp [gt,not_lt_of_gt gt]
  calc
    _ = ∑i,∑j,((if i < j then f i j else 0)+(if j < i then f i j else 0)) := by
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl (fun j _=>E i j)
    _ = (∑i,∑j,if i < j then f i j else 0) +
        (∑i,∑j,if j < i then f i j else 0) := by simp only [Finset.sum_add_distrib]
    _ = upperTriangle f + upperTriangle f := by
      rw [L]
      simp only [upperTriangle,Finset.sum_filter]
    _ = _ := by ring

def integerSignsAt (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ)
    (i j : Fin 6) : Prop :=
    let x := pairRawCorner B i j
    let W := weightedMinor (sixMatrix T) i j
    let c (a b) := x a*x b*W a b
    0 < upperTriangle c ∧
    0 ≤ upperTriangle (fun a b=>c a b*((∑z,x z)-x a-x b-K*B.h.hi))

instance (B T K i j) : Decidable (integerSignsAt B T K i j) := by unfold integerSignsAt; infer_instance

def integerSigns (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) : Prop :=
  ∀ i j : Fin 6,i≠j → integerSignsAt B T K i j

instance (B T K) : Decidable (integerSigns B T K) := by unfold integerSigns; infer_instance

/-- Check just the three same-group pairs and the three different-group pairs.
Row signs within the groups cannot change squared minors. -/
def integerSixSigns (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) : Prop :=
  (∀g : Fin 3,integerSignsAt B T K (g.castAdd 3) (g.natAdd 3)) ∧
  (∀g h : Fin 3,g<h → integerSignsAt B T K (g.castAdd 3) (h.castAdd 3))

instance (B T K) : Decidable (integerSixSigns B T K) := by unfold integerSixSigns; infer_instance

theorem integerSixSigns_all (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) :
    integerSixSigns B T K → integerSigns B T K := by
  intro sign i j ij
  have transport (u z : Fin 6)
      (E : pairRawCorner B i j=pairRawCorner B u z)
      (D : ∀ a b,(sixMinor (sixMatrix T) i j a b)^2=(sixMinor (sixMatrix T) u z a b)^2)
      (checked : integerSignsAt B T K u z) : integerSignsAt B T K i j := by
    have F : weightedMinor (sixMatrix T) i j=weightedMinor (sixMatrix T) u z := by
      funext a b
      exact congrArg (fun x=>x*∏l∈univ.erase a |>.erase b,columnSquareNorm (sixMatrix T) l) (D a b)
    simpa only [integerSignsAt,E,F] using checked
  by_cases h : rowGroup i=rowGroup j
  · let g := rowGroup i
    apply transport (g.castAdd 3) (g.natAdd 3) _ (six_minor_same_group T i j · · ij h) (sign.1 g)
    have e : i.val%3=j.val%3 := congrArg Fin.val h
    have f : (g.castAdd 3).val%3=i.val%3 := congrArg Fin.val (row_group_first g)
    have s : (g.natAdd 3).val%3=i.val%3 := congrArg Fin.val (row_group_second g)
    funext a
    unfold pairRawCorner
    rw [e.symm,f,s]
  · let g := rowGroup i
    let r := rowGroup j
    have ij' : i.val%3≠j.val%3 := fun e=>h (Fin.ext e)
    have nr (u z : Fin 3) (ne : u≠z) :
        pairRawCorner B i j=pairRawCorner B (u.castAdd 3) (z.castAdd 3) := by
      have de : (u.castAdd 3).val%3≠(z.castAdd 3).val%3 := fun e=>
        ne ((row_group_first u).symm.trans ((Fin.ext e).trans (row_group_first z)))
      funext a
      simp only [pairRawCorner,ij',de,false_and,if_false]
    rcases lt_or_gt_of_ne h with hg|hr
    · exact transport (g.castAdd 3) (r.castAdd 3) (nr g r h)
        (fun a b=>six_minor_different_groups T i j a b h) (sign.2 g r hg)
    · exact transport (r.castAdd 3) (g.castAdd 3) (nr r g (Ne.symm h))
        (fun a b=>(six_minor_different_groups T i j a b h).trans (six_minor_swap_rows _ _ _ a b))
        (sign.2 r g hr)

theorem integerSigns_sound (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ)
    (H : 0<B.h.hi) (N : ∀j,0<columnSquareNorm T j)
    (R : ∀j k : Fin 3,j≠k → ∑i,T i j*T i k=0)
    (signs : integerSigns B T K) (i j : Fin 6) (ij : i≠j) :
    let c := pairCorner (lower B) i j
    0 < integralTemplateDen (sixMatrix T) c i j ∧
      FiveSpectral.q K*integralTemplateDen (sixMatrix T) c i j ≤ integralTemplateNum (sixMatrix T) c i j := by
  intro c
  let Z := sixMatrix T
  let d : ℚ := commonDen B
  let P : ℚ := ∏z,(columnSquareNorm Z z:ℚ)
  let x := pairRawCorner B i j
  let W := weightedMinor Z i j
  let e (a b) := x a*x b*W a b
  let diffInt (a b) := e a b*((∑z,x z)-x a-x b-K*B.h.hi)
  have ww (a b : Fin 6) : W a b=W b a := by
    unfold W weightedMinor
    rw [Finset.erase_right_comm]
    congr 1
    ring
  have es (a b : Fin 6) : e a b=e b a := by
    unfold e
    rw [ww a b,mul_comm (x a) (x b)]
  have ez (a : Fin 6) : e a a=0 := by simp [e,W,weightedMinor]
  have ds (a b : Fin 6) : diffInt a b=diffInt b a := by
    unfold diffInt
    rw [es a b]
    ring
  have dz (a : Fin 6) : diffInt a a=0 := by simp [diffInt,ez]
  have nn := (six_column_gram T N R).1
  have pp : 0<P := prod_pos (fun z _=>by exact_mod_cast nn z)
  have dp : 0<d := by
    unfold d commonDen
    push_cast
    exact mul_pos (by norm_num [FiveSpectral.S]) (by exact_mod_cast H)
  have u (a) : (x a:ℚ)=d*c a := pairRawCorner_scaled B H i j a
  have w (a b) : (W a b:ℚ)=P*integralMinorWeight Z i j a b := minor_scaled Z nn i j a b
  have e' (a b) : (e a b:ℚ)=(d^2*P)*(c a*c b*integralMinorWeight Z i j a b) := by
    dsimp only [e]
    push_cast
    rw [u,u,w]
    ring
  have K' : (K:ℚ)*(B.h.hi:ℚ)=d*FiveSpectral.q K := by
    unfold d commonDen FiveSpectral.q
    push_cast
    have sp : (FiveSpectral.S:ℚ)≠0 := by norm_num [FiveSpectral.S]
    field_simp [sp] <;> ring
  have den : ((∑a,∑b,e a b:ℤ):ℚ)=d^2*P*integralTemplateDen Z c i j := by
    push_cast
    simp only [e',integralTemplateDen,mul_sum]
  have shift (a b) :
      ((e a b*((∑z,x z)-x a-x b-K*B.h.hi):ℤ):ℚ)=
      (d^3*P)*((c a*c b*integralMinorWeight Z i j a b)*
        (((∑z,c z)-c a-c b)-FiveSpectral.q K)) := by
    push_cast
    simp only [e',K',u,←mul_sum]
    ring
  have diff : ((∑a,∑b,e a b*((∑z,x z)-x a-x b-K*B.h.hi):ℤ):ℚ)=
      (d^3*P)*(integralTemplateNum Z c i j-FiveSpectral.q K*integralTemplateDen Z c i j) := by
    simp only [Int.cast_sum,shift]
    simp only [integralTemplateNum,integralTemplateDen,mul_sum,←Finset.sum_sub_distrib,mul_sub]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have positive : 0<((∑a,∑b,e a b:ℤ):ℚ) := by
    rw [doubled_upperTriangle e es ez]
    exact_mod_cast (mul_pos (by decide : (0:ℤ)<2) (signs i j ij).1)
  have nonnegative : 0≤((∑a,∑b,e a b*((∑z,x z)-x a-x b-K*B.h.hi):ℤ):ℚ) := by
    change 0≤((∑a,∑b,diffInt a b:ℤ):ℚ)
    rw [doubled_upperTriangle diffInt ds dz]
    exact_mod_cast (mul_nonneg (by decide : (0:ℤ)≤2) (signs i j ij).2)
  rw [den] at positive
  rw [diff] at nonnegative
  exact ⟨pos_of_mul_pos_right positive (by positivity),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right nonnegative (by positivity))⟩

#print axioms integerSigns_sound
#print axioms integerSixSigns_all
end VolumePaper.PairEnd.SixExplicitCore
