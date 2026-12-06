import VolumePaper.FixedEndInverseRidge
import VolumePaper.ExpansionFixed

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.Design
noncomputable section

private theorem unit_inverse_square_cap {m : ℕ} (G : Square m) (hG : G.PosSemidef) :
    ((1 : Square m)-((1+G)⁻¹)^2).PosSemidef := by
  let A := 1+G
  let H := A⁻¹
  have ha : A.PosDef := Matrix.PosDef.one.add_posSemidef hG
  have au : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  have hs : Hᴴ=H := ha.inv.isHermitian.eq
  have ap : (G+G+G*G).PosSemidef := (hG.add hG).add (by simpa [pow_two] using hG.pow 2)
  have k : G+G+G*G=A*A-1 := by
    dsimp only [A]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
    abel
  have r := ap.mul_mul_conjTranspose_same H
  rw [hs,k,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,←Matrix.mul_assoc H A A,
    show H*A=1 from nonsing_inv_mul _ au,Matrix.one_mul,show A*H=1 from mul_nonsing_inv _ au] at r
  simpa [pow_two,H,A] using r

private theorem ridge_inverse_square_entry_bound {m : ℕ} (G : Square m) (hG : G.PosSemidef)
    (s : ℝ) (hs : 0<s) (i j : Fin m) :
    |(((s • (1 : Square m)+G)⁻¹)^2) i j|≤(s^2)⁻¹ := by
  let T := s⁻¹ • G
  have tp : T.PosSemidef := hG.smul (inv_nonneg.mpr hs.le)
  let H := (1+T)⁻¹
  have hA : (1+T).PosDef := Matrix.PosDef.one.add_posSemidef tp
  have HT : Hᵀ=H := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have diag (i : Fin m) : (∑ a,(H i a)^2)≤1 := by
    have z := (unit_inverse_square_cap T tp).diag_nonneg (i:=i)
    change 0≤((1 : Square m)-H^2) i i at z
    have s : (H^2) i i=∑ a,(H i a)^2 := by
      rw [pow_two,show H*H=H*Hᵀ by rw [HT]]
      simp [Matrix.mul_apply,Matrix.transpose_apply,pow_two]
    simpa [Matrix.one_apply,s,sub_nonneg] using z
  have tr : (H^2) i j=∑ k,H i k*H j k := by
    rw [pow_two,show H*H=H*Hᵀ by rw [HT],Matrix.mul_apply]
    rfl
  have abs : |(H^2) i j|≤1 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (H i) (H j)
    rw [tr]
    have h₀ (k : Fin m) : 0≤∑ a,(H k a)^2 := sum_nonneg (fun a _ => sq_nonneg _)
    have u := (mul_le_mul (diag i) (diag j) (h₀ j) zero_le_one)
    have sq := cs.trans (by simpa using u)
    exact abs_le_of_sq_le_sq (by simpa only [one_pow] using sq) zero_le_one
  have e : s • (1 : Square m)+G=s • (1+T) := by
    rw [smul_add,show s • T=(s*s⁻¹) • G from smul_smul s s⁻¹ G,mul_inv_cancel₀ hs.ne',one_smul]
  rw [e,inv_smul_real _ hs.ne' hA.det_pos.ne']
  have p : (s⁻¹ • H)^2=(s^2)⁻¹ • H^2 := by
    rw [pow_two,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    · exact (mul_inv _ _).symm
    · exact (pow_two H).symm
  change |((s⁻¹ • H)^2) i j|≤(s^2)⁻¹
  rw [p,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(s^2)⁻¹)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left abs (by positivity : 0≤(s^2)⁻¹)

/-- The one-sided signed perturbation bound on the inverse trace. A
within-type error needs a lower bound, while a between-type error needs
an absolute bound. Every term is a physical matrix entry. -/
theorem inverse_tangent_repeated_noise {m : ℕ} {ι : Type*} (type : Fin m → ι)
    (G Q : Square m) (gp : G.PosSemidef) (qp : Q.PosDef)
    (s e : ℝ) (hs : 0<s) (he : 0≤e)
    (same : ∀ i j, type i=type j → ∀ k,G i k=G j k)
    (diag : ∀ i,Q i i-G i i-s≤e)
    (within : ∀ i j,i≠j → type i=type j → -e≤Q i j-G i j)
    (between : ∀ i j,type i≠type j → |Q i j-G i j|≤e) :
    (s • (1 : Square m)+G)⁻¹.trace-(m:ℝ)^2*e/s^2≤Q⁻¹.trace := by
  let A := s • (1 : Square m)+G
  let P := A⁻¹
  let E := Q-A
  have ap : A.PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef gp
  have au : IsUnit A.det := isUnit_iff_ne_zero.mpr ap.det_pos.ne'
  have q : (P*Q*P).trace=P.trace+((P^2)*E).trace := by
    have e' : Q=A+E := by dsimp [E]; abel
    rw [e',Matrix.mul_add,Matrix.add_mul,trace_add,show P*A=1 from nonsing_inv_mul _ au,Matrix.one_mul]
    rw [trace_mul_cycle,pow_two]
  have tan := VolumePaper.ExpansionFixed.trace_inverse_tangent A Q ap qp
  change 2*P.trace-(P*Q*P).trace≤_ at tan
  rw [q] at tan
  have bound (i j : Fin m) : (P^2) i j*E j i≤(s^2)⁻¹*e := by
    have ab := ridge_inverse_square_entry_bound G gp s hs i j
    change |(P^2) i j|≤_ at ab
    have pd (i : Fin m) : 0≤(P^2) i i := (ap.inv.posSemidef.pow 2).diag_nonneg
    by_cases eq : i=j
    · subst j
      have d : E i i≤e := by simpa [E,A,Matrix.one_apply,sub_sub,add_comm] using diag i
      exact (mul_le_mul_of_nonneg_left d (pd i)).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ab) he)
    by_cases equal : type i=type j
    · have neg : (P^2) i j≤0 := by
        let T := s⁻¹ • G
        have ht := gp.smul (inv_nonneg.mpr hs.le)
        have a : A=s • (1+T) := by
          dsimp only [A,T]
          rw [smul_add,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
        have n := VolumePaper.ExpansionFixed.repeated_inverse_square_sign T ht i j eq
          (fun k => by simp [T,same i j equal k])
        change (A⁻¹^2) i j≤0
        rw [a,inv_smul_real _ hs.ne' (Matrix.PosDef.one.add_posSemidef ht).det_pos.ne',
          pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_two,Matrix.smul_apply,smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa only [T,pow_two] using n)
      have d : -e≤E j i := by simpa [E,A,Matrix.one_apply,Ne.symm eq] using within j i (Ne.symm eq) equal.symm
      have v : -(P^2) i j≤(s^2)⁻¹ := (neg_le_abs _).trans ab
      calc
        _ ≤ (P^2) i j*(-e) := mul_le_mul_of_nonpos_left d neg
        _ = -(P^2) i j*e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right v he
    · have d : |E j i|≤e := by simpa [E,A,Matrix.one_apply,Ne.symm eq] using between j i (Ne.symm equal)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ab d (abs_nonneg _) (by positivity))
  have htrace : ((P^2)*E).trace≤(m:ℝ)^2*e/s^2 := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    calc
      _ ≤ ∑ _i : Fin m,∑ _j : Fin m,(s^2)⁻¹*e := sum_le_sum (fun i _ => sum_le_sum (fun j _ => bound i j))
      _ = _ := by simp [div_eq_mul_inv]; ring
  linarith only [tan,htrace]

#print axioms inverse_tangent_repeated_noise

end
end VolumePaper.FixedEnd
