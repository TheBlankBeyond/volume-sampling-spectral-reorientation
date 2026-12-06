import VolumePaper.MultiEndRidgeLaw

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- The Gaussian companion's regularized deletion estimate (1). All
determinantal averages and the supporting-line inequality are proved on
the given physical Gram. Only the unregularized minor floors enter. -/
theorem ridge_budget_from_minor_floors {s t : ℕ} (st : s≤t) (P : Square s) (hP : P.PosDef)
    (b h q d B : ℝ) (hb : 0<b) (hh : 0<h) (hq : 0<q) (hd : 0≤d)
    (minorFloor : ∀ J : Finset (Fin s),((J.card:ℝ)-h)/(b*((t:ℝ)-J.card+h))
      ≤ (principal P J)⁻¹.trace)
    (budget : q*(P+(q*d) • (1 : Square s))⁻¹.trace≤B) :
    q*((s:ℝ)-h-B*d) ≤ b*B*((t:ℝ)-s+h+B*d) := by
  classical
  let c := (t:ℝ)-s+h
  let a := (s:ℝ)-h
  let K := P+(q*d) • (1 : Square s)
  let Z := K⁻¹.trace
  let E := (q*d)*Z
  let T := c+E
  have cp : 0<c := by
    have : (s:ℝ)≤t := by exact_mod_cast st
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr this) hh
  have hK : K.PosDef := hP.add_posSemidef (Matrix.PosSemidef.one.smul (mul_nonneg hq.le hd))
  have zp : 0≤Z := hK.inv.posSemidef.trace_nonneg
  have en : 0≤E := mul_nonneg (mul_nonneg hq.le hd) zp
  have tp : 0<T := add_pos_of_pos_of_nonneg cp en
  have bpos : 0≤B := (mul_nonneg hq.le zp).trans budget
  have ac : 0≤a+c := by dsimp only [a,c]; linarith only [Nat.cast_nonneg (α:=ℝ) t]
  obtain ⟨p,pp,one,tr,avg⟩ := ridge_deletion_law P hP (q*d) (mul_nonneg hq.le hd)
  let j (I : Finset (Fin s)) : ℝ := Iᶜ.card
  let err (I : Finset (Fin s)) := (principal P I)⁻¹.trace
  change (∑I,p I*j I)=E at avg
  change (∑I,p I*err I)=Z at tr
  have line (I : Finset (Fin s)) :
      (a-E)*T-(a+c)*(j I-E) ≤ b*err I*T^2 := by
    have card : (I.card:ℝ)=s-j I := by
      dsimp [j]
      rw [card_compl,Fintype.card_fin,Nat.cast_sub ((card_le_univ I).trans_eq (Fintype.card_fin _))]
      ring
    have den : 0<c+j I := add_pos_of_pos_of_nonneg cp (Nat.cast_nonneg _)
    have floor := minorFloor I
    rw [card] at floor
    have eq1 : (s:ℝ)-j I-h=a-j I := by dsimp [a]; ring
    have eq2 : (t:ℝ)-(s-j I)+h=c+j I := by dsimp [c]; ring
    rw [eq1,eq2] at floor
    have lo := (div_le_iff₀ (mul_pos hb den)).mp floor
    change a-j I≤err I*(b*(c+j I)) at lo
    apply le_of_mul_le_mul_right (a:=c+j I) _ den
    have square := mul_nonneg ac (sq_nonneg (j I-E))
    have mult := mul_le_mul_of_nonneg_right lo (sq_nonneg T)
    dsimp [T] at mult ⊢
    nlinarith only [mult,square]
  have total := sum_le_sum (s:=univ) (fun I _ => mul_le_mul_of_nonneg_left (line I) (pp I))
  have ls (I : Finset (Fin s)) :
      p I*((a-E)*T-(a+c)*(j I-E)) =
        ((a-E)*T+(a+c)*E)*p I-(a+c)*(p I*j I) := by ring
  have rs (I : Finset (Fin s)) : p I*(b*err I*T^2) = (b*T^2)*(p I*err I) := by ring
  simp only [ls,rs,sum_sub_distrib,←mul_sum,one,avg,tr,mul_one] at total
  have central : a-E≤b*Z*(c+E) := by
    apply le_of_mul_le_mul_right (a:=T) _ tp
    change (a-E)*T ≤ b*Z*T*T
    nlinarith only [total]
  have high : E≤B*d := by
    simpa [E,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right budget hd
  calc
    _ ≤ q*(a-E) := mul_le_mul_of_nonneg_left (by change a-B*d≤a-E; linarith) hq.le
    _ ≤ q*(b*Z*(c+E)) := mul_le_mul_of_nonneg_left central hq.le
    _ = b*(q*Z)*(c+E) := by ring
    _ ≤ b*B*(c+B*d) := mul_le_mul (mul_le_mul_of_nonneg_left budget hb.le)
      (by linarith only [high] : c+E≤c+B*d) tp.le (mul_nonneg hb.le bpos)

#print axioms ridge_budget_from_minor_floors
end VolumePaper.MultiEnd
