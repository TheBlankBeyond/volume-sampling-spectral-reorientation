import VolumePaper.PairEndFiveCoreCertificate

namespace VolumePaper.PairEnd.FiveSpectral
open Matrix

structure IntegralCoreRow where
  n : ℤ
  cA : ℤ
  cU : ℤ
  cV : ℤ
  eA : ℤ
  eU : ℤ
  eV : ℤ
  dP : ℤ
  dV : ℤ
  dU : ℤ
deriving DecidableEq

def integralCoreRow (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) : IntegralCoreRow :=
  let i := l.succAbove 0
  let j := l.succAbove 1
  let W := columnSquareNorm T 0
  let P := columnSquareNorm T 1
  let N := columnSquareNorm T 2
  let u := T i 2
  let v := T j 2
  ⟨N*(coreMinor T l)^2,
    W*(T j 1*u-T i 1*v)^2, W*N*(T j 1)^2, W*N*(T i 1)^2,
    P*(T i 0*v-T j 0*u)^2, P*N*(T j 0)^2, P*N*(T i 0)^2,
    W*P*N, W*P*u^2, W*P*v^2⟩

def IntegralCoreRow.first (s : IntegralCoreRow) (A U V : ℤ) : ℤ := s.cA*A+s.cU*U+s.cV*V
def IntegralCoreRow.second (s : IntegralCoreRow) (A U V : ℤ) : ℤ := s.eA*A+s.eU*U+s.eV*V
def IntegralCoreRow.determinant (s : IntegralCoreRow) (A U V : ℤ) : ℤ := s.dP*U*V+s.dV*A*V+s.dU*A*U

theorem integral_covariance (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) (B : Box) (loads : Fin 3→ℤ)
    (pos : 0<(integralCoreRow T l).n) :
    let s := integralCoreRow T l
    let A := B.a.lo
    let U := loads (l.succAbove 0)
    let V := loads (l.succAbove 1)
    coreCovRat B T (fun k=>q (loads k)) l =
      (((s.first A U V:ℤ):ℚ)/((s.n:ℚ)*S),((s.second A U V:ℤ):ℚ)/((s.n:ℚ)*S),
        ((s.determinant A U V:ℤ):ℚ)/((s.n:ℚ)*S^2)) := by
  have h : (0:ℚ)<(columnSquareNorm T 2:ℚ)*(coreMinor T l:ℚ)^2 := by
    change 0<columnSquareNorm T 2*(coreMinor T l)^2 at pos
    exact_mod_cast pos
  have h0 : (columnSquareNorm T 2:ℚ)≠0 := fun z=>by rw [z,zero_mul] at h;exact lt_irrefl _ h
  have h1 : (coreMinor T l:ℚ)≠0 := fun z=>by rw [z,zero_pow (by decide : 2≠0),mul_zero] at h;exact lt_irrefl _ h
  dsimp only [integralCoreRow,IntegralCoreRow.first,IntegralCoreRow.second,IntegralCoreRow.determinant,coreCovRat,q]
  push_cast
  congr 1
  · field_simp [S] <;> ring
  · congr 1 <;> field_simp [S] <;> ring

def integralSign (r : IntegralCoreRow) (b h A I U V K : ℤ) : Prop :=
  let c := r.first A U V
  let e := r.second A U V
  let d := r.determinant A U V
  let t := e*S+h*c
  let den := r.n*b^2*S+b*t+h*d
  let num := (c+e)*b^2*S-I*b*t+(b*(S+h)-2*I*h)*d
  0<den ∧ (K-S)*den≤num

instance (r : IntegralCoreRow) (b h A I U V K : ℤ) : Decidable (integralSign r b h A I U V K) := by unfold integralSign;infer_instance

theorem rational_sign (n b h A c e d K : ℚ) (np : 0<n) (hp : 0<h)
    (den : 0<n*b^2*S+b*(e*S+h*c)+h*d)
    (mark : (K-S)*(n*b^2*S+b*(e*S+h*c)+h*d)≤
      (c+e)*b^2*S-A*b*(e*S+h*c)+(b*(S+h)-2*A*h)*d) :
    let B := b/S
    let a := B/(h/S)
    let α := A/S
    let C := c/(n*S)
    let E := e/(n*S)
    let D := d/(n*S^2)
    let W := B*C+a*E
    K/S≤1+(a*B*(C+E)-α*W+(a+B-2*α)*D)/(a*B+W+D) := by
  let L : ℚ := n*b^2*S+b*(e*S+h*c)+h*d
  let N : ℚ := (c+e)*b^2*S-A*b*(e*S+h*c)+(b*(S+h)-2*A*h)*d
  have sc : (0:ℚ)<S := by norm_num [S]
  have ln : L≠0 := den.ne'
  have head : (b/S)/(h/S)=b/h := div_div_div_cancel_right₀ sc.ne' b h
  dsimp only
  rw [head]
  have ed : b/h*(b/S)+(b/S*(c/(n*S))+b/h*(e/(n*S)))+d/(n*S^2)=L/(n*h*S^2) := by
    dsimp only [L];field_simp <;> ring
  have en : b/h*(b/S)*(c/(n*S)+e/(n*S))-A/S*(b/S*(c/(n*S))+b/h*(e/(n*S)))+
      (b/h+b/S-2*(A/S))*(d/(n*S^2))=N/(n*h*S^3) := by
    dsimp only [N];field_simp <;> ring
  rw [ed,en,show N/(n*h*S^3)/(L/(n*h*S^2))=N/(S*L) by field_simp <;> ring]
  have dpos : 0<L := den
  change (K-S)*L≤N at mark
  have t : (K-S)/S≤N/(S*L) := (div_le_div_iff₀ sc (mul_pos sc dpos)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left mark sc.le])
  rw [sub_div,div_self sc.ne'] at t
  linarith only [t]

end VolumePaper.PairEnd.FiveSpectral
