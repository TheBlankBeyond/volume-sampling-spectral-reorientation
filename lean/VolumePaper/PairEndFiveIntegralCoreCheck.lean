import VolumePaper.PairEndFiveCoreCertificate

namespace VolumePaper.PairEnd.FiveSpectral
open Matrix Finset
open scoped BigOperators

def integralLoads (B : Box) : Fin 3→ℤ := ![B.j.lo,B.f.lo,0]

def coreScaledSums (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ)
    (l : Fin 3) : ℤ×ℤ×ℤ×ℤ :=
  let i := l.succAbove 0
  let j := l.succAbove 1
  let w (k : Fin 3) := T k 0
  let p (k : Fin 3) := T k 1
  let v (k : Fin 3) := T k 2
  let W := columnSquareNorm T 0
  let P := columnSquareNorm T 1
  let N := columnSquareNorm T 2
  let det := (coreMinor T l)^2
  let A := B.a.lo
  let u := integralLoads B i
  let z := integralLoads B j
  (N*det,
   W*(A*(p j*v i-p i*v j)^2+N*(p j^2*u+p i^2*z)),
   P*(A*(w i*v j-w j*v i)^2+N*(w j^2*u+w i^2*z)),
   W*P*(N*u*z+A*(v i^2*z+v j^2*u)))

def integralCoreSign (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) (K : ℤ) : Bool :=
  let (N,C,E,D) := coreScaledSums B T l
  let b := B.b.lo
  let H := B.h.hi
  let I := B.a.hi
  let X := E*S+H*C
  let top := (C+E)*b*b*S-I*b*X+(b*(S+H)-2*I*H)*D
  let bot := N*b*b*S+b*X+H*D
  decide (0<bot ∧ (K-S)*bot≤top)

def integralCoreCheck (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) : Bool :=
  decide ((∀ j,0<columnSquareNorm T j) ∧
    (∀ j k : Fin 3,j≠k → ∑ i,T i j*T i k=0) ∧ (∀l,coreMinor T l≠0) ∧
    0<B.b.lo ∧ 0<B.h.hi ∧ B.h.hi≤S ∧ 0≤B.a.lo ∧ 0≤B.j.lo ∧ 0≤B.f.lo ∧
    B.a.hi≤B.b.lo ∧ K≤B.b.lo+B.f.lo) &&
    decide (∀l,integralCoreSign B T l K=true)

theorem core_atom_cast (B : Box) (i : Fin 3) :
    coreGroupRat B i=q (integralLoads B i) := by
  fin_cases i <;> norm_num [coreGroupRat,integralLoads,q,S]

theorem coreScaled_eq (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3)
    (H : 0<columnSquareNorm T 2) (ld : coreMinor T l≠0) :
    let (N,C,E,D) := coreScaledSums B T l
    let p := coreCovRat B T (coreGroupRat B) l
    p.1=(C:ℚ)/((N:ℚ)*S) ∧
    p.2.1=(E:ℚ)/((N:ℚ)*S) ∧
    p.2.2=(D:ℚ)/((N:ℚ)*S^2) := by
  let n : ℚ := columnSquareNorm T 2
  let d : ℚ := coreMinor T l
  have np : 0<n := by change (0:ℚ)<(columnSquareNorm T 2:ℚ); exact_mod_cast H
  have dn : d≠0 := by change (coreMinor T l:ℚ)≠0; exact_mod_cast ld
  have s : (S:ℚ)≠0 := by norm_num [S]
  simp only [coreCovRat,coreScaledSums,core_atom_cast,q,Int.cast_add,Int.cast_mul,
    Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  split_ands
  all_goals field_simp [np.ne',dn,s] <;> ring

private theorem scaledPay {N C E D b H I S : ℚ} (N0 : N≠0) (H0 : H≠0) (S0 : S≠0)
    (bottom : N*b*b*S+b*(E*S+H*C)+H*D≠0) :
    let x := b/H
    let y := b/S
    let α := I/S
    let p := C/(N*S)
    let q := E/(N*S)
    let d := D/(N*S^2)
    let w := y*p+x*q
    1+(x*y*(p+q)-α*w+(x+y-2*α)*d)/(x*y+w+d)=
      1+((C+E)*b*b*S-I*b*(E*S+H*C)+(b*(S+H)-2*I*H)*D)/
        ((N*b*b*S+b*(E*S+H*C)+H*D)*S) := by
  dsimp only
  have Y : b/H*(b/S)+(b/S*(C/(N*S))+b/H*(E/(N*S)))+D/(N*S^2)=
    (N*b*b*S+b*(E*S+H*C)+H*D)/(H*N*S^2) := by
      field_simp [N0,H0,S0] <;> ring
  rw [Y]
  field_simp [N0,H0,S0,bottom] <;> ring

set_option maxHeartbeats 1500000 in
theorem integralCoreCheck_sound (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ)
    (valid : integralCoreCheck B T K=true) : coreCheck B T K=true := by
  obtain ⟨c,U⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨norm,gram,minor,b,H,H1,A,G,F,cap,rep⟩ := of_decide_eq_true c
  have sp : (0:ℚ)<S := by norm_num [S]
  have unit_nonneg {i : ℤ} (p : 0 ≤ i) : 0≤q i := div_nonneg (by exact_mod_cast p) sp.le
  have unit_pos {i : ℤ} (p : 0 < i) : 0<q i := div_pos (by exact_mod_cast p) sp
  have unit_mono {i j : ℤ} (p : i≤j) : q i≤q j :=
    div_le_div_of_nonneg_right (by exact_mod_cast p) sp.le
  have h1 : q B.h.hi≤1 := (unit_mono H1).trans_eq (by norm_num [q,S])
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,?_⟩
  · apply decide_eq_true
    refine ⟨norm,gram,minor,unit_pos b,unit_pos H,h1,unit_nonneg A,?_,unit_mono cap,?_⟩
    · intro i
      fin_cases i
      · exact unit_nonneg G
      · exact unit_nonneg F
      · exact le_rfl
    · intro l
      let P := coreScaledSums B T l
      let N := P.1
      let C := P.2.1
      let E := P.2.2.1
      let D := P.2.2.2
      let X := E*S+B.h.hi*C
      let top := (C+E)*B.b.lo*B.b.lo*S-B.a.hi*B.b.lo*X+(B.b.lo*(S+B.h.hi)-2*B.a.hi*B.h.hi)*D
      let bot := N*B.b.lo*B.b.lo*S+B.b.lo*X+B.h.hi*D
      obtain ⟨botp,ineq⟩ := of_decide_eq_true ((of_decide_eq_true U :
        ∀ l,integralCoreSign B T l K=true) l)
      change 0<bot at botp
      change (K-S)*bot≤top at ineq
      have N0 : 0<N := mul_pos (norm 2) (sq_pos_of_ne_zero (minor l))
      have Nq : 0<(N:ℚ) := by exact_mod_cast N0
      have Hq : 0<(B.h.hi:ℚ) := by exact_mod_cast H
      have botq : 0<(bot:ℚ) := by exact_mod_cast botp
      have E1 := (coreScaled_eq B T l (norm 2) (minor l)).1
      have E2 := (coreScaled_eq B T l (norm 2) (minor l)).2.1
      have E3 := (coreScaled_eq B T l (norm 2) (minor l)).2.2
      change (coreCovRat B T (coreGroupRat B) l).1=(C:ℚ)/((N:ℚ)*S) at E1
      change (coreCovRat B T (coreGroupRat B) l).2.1=(E:ℚ)/((N:ℚ)*S) at E2
      change (coreCovRat B T (coreGroupRat B) l).2.2=(D:ℚ)/((N:ℚ)*S^2) at E3
      have Bq : (N:ℚ)*B.b.lo*B.b.lo*S+(B.b.lo:ℚ)*((E:ℚ)*S+(B.h.hi:ℚ)*C)+(B.h.hi:ℚ)*D=bot :=
        by dsimp [bot,X];push_cast;ring
      have topq : (top:ℚ)=
          ((C:ℚ)+E)*B.b.lo*B.b.lo*S-(B.a.hi:ℚ)*B.b.lo*((E:ℚ)*S+(B.h.hi:ℚ)*C)+
            ((B.b.lo:ℚ)*((S:ℚ)+B.h.hi)-2*(B.a.hi:ℚ)*B.h.hi)*D := by
        dsimp [top,X];push_cast;ring
      have p : (K:ℚ)/S≤1+(top:ℚ)/((bot:ℚ)*S) := by
        have leQ : ((K:ℚ)-S)*(bot:ℚ)≤(top:ℚ) := by exact_mod_cast ineq
        rw [←sub_le_iff_le_add',div_sub_one sp.ne',div_le_div_iff₀ sp (mul_pos botq sp)]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right leQ sp.le
      unfold corePayRat
      simp only [E1,E2,E3,q,div_div_div_cancel_right₀ sp.ne']
      have eq := scaledPay Nq.ne' Hq.ne' sp.ne' (by rw [Bq];exact botq.ne')
        (C:=C) (E:=E) (D:=D) (I:=B.a.hi)
      dsimp only at eq
      rw [Bq,←topq] at eq
      exact p.trans_eq eq.symm
  · apply decide_eq_true
    change q K≤q B.b.lo+q B.f.lo
    unfold q
    rw [←add_div,←Int.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast rep) sp.le

end VolumePaper.PairEnd.FiveSpectral
