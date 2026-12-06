import VolumePaper.PairEndDirectEqualize
import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model
open scoped Classical BigOperators
noncomputable section

def mean (s d : Fin 3→ℝ) := ∑i,s i*d i
def variance (s d : Fin 3→ℝ) := s 0*s 1*(d 0-d 1)^2+s 0*s 2*(d 0-d 2)^2+s 1*s 2*(d 1-d 2)^2
def weakDiagonal (s T d : Fin 3→ℝ) (A : ℝ) (l : Fin 3) :=
  (A*(mean s d-d l)^2+∑i,T i*s i*(d i-d l)^2)/variance s d
def minorValue (s T : Fin 3→ℝ) (A : ℝ) (l : Fin 3) :=
  let i := l.succAbove 0
  let j := l.succAbove 1
  (T i*T j+A*(s i*T j+s j*T i))/s l

theorem weighted_variance (s d : Fin 3→ℝ) (norm : ∑i,s i=1) :
    (∑i,s i*(d i-mean s d)^2)=variance s d := by
  have sum := norm
  rw [Fin.sum_univ_three] at sum
  simp only [mean,variance,Fin.sum_univ_three]
  linear_combination
    ((s 0*d 0+s 1*d 1+s 2*d 2)^2-(s 0*d 0^2+s 1*d 1^2+s 2*d 2^2))*sum

theorem prescribed_axis (s d : Fin 3→ℝ) (sp : ∀i,0<s i) (norm : ∑i,s i=1)
    (vp : 0<variance s d) :
    ∃O : Square 3,Orthogonal O ∧ (∀i,O i 2=Real.sqrt (s i)) ∧
      ∀i,O i 1=Real.sqrt (s i)*(d i-mean s d)/Real.sqrt (variance s d) := by
  let V := variance s d
  let w (i : Fin 3) := Real.sqrt (s i)
  let u (i : Fin 3) := w i*(d i-mean s d)/Real.sqrt V
  let X : RMat 3 2 := fun i => ![u i,w i]
  have ww (i) : w i*w i=s i := Real.mul_self_sqrt (sp i).le
  have rv : 0<Real.sqrt V := Real.sqrt_pos.mpr vp
  have vv : Real.sqrt V^2=V := Real.sq_sqrt vp.le
  have ws : (∑i,w i*w i)=1 := by simpa only [ww] using norm
  have mean0 : ∑i,s i*(d i-mean s d)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul,mean,sub_self]
  have us : (∑i,u i*u i)=1 := by
    have each i : u i*u i=s i*(d i-mean s d)^2/V := by
      rw [show u i*u i=(w i*w i)*(d i-mean s d)^2/(Real.sqrt V)^2 by dsimp [u];ring,ww,vv]
    simp only [each,←sum_div,weighted_variance s d norm]
    exact div_self vp.ne'
  have uw : (∑i,u i*w i)=0 := by
    have each i : u i*w i=s i*(d i-mean s d)/Real.sqrt V := by dsimp [u];rw [←ww i];ring
    simp only [each,←sum_div,mean0,zero_div]
  have px : Parseval X := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact us
    · exact uw
    · change (∑i,w i*u i)=0;simpa only [mul_comm] using uw
    · exact ws
  obtain ⟨O,ho,cols⟩ := extend_parseval (Fin.natAddEmb 1 : Fin 2 ↪ Fin 3) X px
  exact ⟨O,ho,fun i => cols i 1,fun i => cols i 0⟩

end
end VolumePaper.PairEnd.FiveWeak
