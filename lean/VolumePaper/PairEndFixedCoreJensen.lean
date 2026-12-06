import VolumePaper.PairEndFixedCoreMerit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped MatrixOrder
noncomputable section

theorem inverse_mixture_positive {d : ℕ} {ι : Type*} [Fintype ι] (coeff : ι→ℝ) (nonneg : ∀i,0≤coeff i) (total : ∑i,coeff i=1)
    (A : ι→Square d) (pos : ∀i,(A i).PosDef) (L : Square d) (lp : L.PosDef)
    (mix : ∑i,coeff i • A i=L) : ((∑i,coeff i • (A i)⁻¹)-L⁻¹).PosSemidef := by
  let T := L⁻¹
  have inv (i) : (A i)⁻¹*A i=1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pos i).isUnit)
  have ri (i) : A i*(A i)⁻¹=1 := mul_eq_one_comm.mp (inv i)
  have tL : T*L=1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp lp.isUnit)
  have sq (i) : ((A i)⁻¹-T-T+T*A i*T).PosSemidef := by
    have ps := (pos i).posSemidef.mul_mul_conjTranspose_same ((A i)⁻¹-T)
    have sym : ((A i)⁻¹-T)ᴴ=(A i)⁻¹-T := by rw [conjTranspose_sub,(pos i).inv.isHermitian.eq,lp.inv.isHermitian.eq]
    rw [sym] at ps
    have e : ((A i)⁻¹-T)*A i*((A i)⁻¹-T)=(A i)⁻¹*A i*(A i)⁻¹-(A i)⁻¹*A i*T-T*(A i*(A i)⁻¹)+T*A i*T := by noncomm_ring
    rwa [e,inv,ri,one_mul,one_mul,Matrix.mul_one] at ps
  have add := Matrix.posSemidef_sum univ (fun i _ => (sq i).smul (nonneg i))
  have linear (i) : coeff i • (T*A i*T)=T*(coeff i • A i)*T := by simp only [Matrix.mul_smul,Matrix.smul_mul]
  simp only [smul_add,smul_sub,linear,sum_add_distrib,sum_sub_distrib] at add
  have mean : (∑i,coeff i • T)=T := by rw [←Finset.sum_smul,total,one_smul]
  rw [mean,←Finset.sum_mul,←Finset.mul_sum,mix,tL,one_mul] at add
  convert add using 1 <;> abel

theorem fixed_core_jensen {d : ℕ} {ι : Type*} [Fintype ι] (coeff : ι→ℝ) (nonneg : ∀i,0≤coeff i) (total : ∑i,coeff i=1)
    (H : Square d) (hp : H.PosDef) (a : ℝ) (cross : (H*H-a • H).PosSemidef)
    (Q : ι→Square d) (qp : ∀i,(Q i).PosSemidef) (U : Square d) (up : U.PosSemidef)
    (mix : ∑i,coeff i • Q i=U) :
    ∑i,coeff i*fixedCoreMerit H (Q i) a≤fixedCoreMerit H U a := by
  let W := H*H-a • H
  let C := (H-a • 1).trace
  have hh : (∑i,coeff i • H)=H := by rw [←Finset.sum_smul,total,one_smul]
  have sm : (∑i,coeff i • (H+Q i))=H+U := by simp only [smul_add,sum_add_distrib,hh,mix]
  have j := inverse_mixture_positive coeff nonneg total (fun i=>H+Q i) (fun i=>hp.add_posSemidef (qp i))
    (H+U) (hp.add_posSemidef up) sm
  have t := nonneg_product_trace _ W j cross
  simp only [Matrix.sub_mul,trace_sub,Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul] at t
  have eq (i) := fixed_core_merit_identity H (Q i) a (hp.add_posSemidef (qp i))
  have row (i) : coeff i*fixedCoreMerit H (Q i) a=coeff i*C-coeff i*((H+Q i)⁻¹*W).trace := by
    rw [eq];exact mul_sub _ _ _
  simp_rw [row]
  rw [fixed_core_merit_identity H U a (hp.add_posSemidef up),sum_sub_distrib,←Finset.sum_mul,total,one_mul]
  change C-(∑i,coeff i*((H+Q i)⁻¹*W).trace)≤C-((H+U)⁻¹*W).trace
  linarith only [t]

end
end VolumePaper.PairEnd
