import VolumePaper.PairEndFiveFixedCorePhysical
import VolumePaper.PairEndFiveAnalyticTargets

namespace VolumePaper.PairEnd.FiveSpectral
open Matrix Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

def coreGroupRat (B : Box) : Fin 3→ℚ := ![q B.j.lo,q B.f.lo,0]

def coreMinor (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) : ℤ :=
  T (l.succAbove 0) 0*T (l.succAbove 1) 1-
    T (l.succAbove 1) 0*T (l.succAbove 0) 1

/-- All arithmetic on the lower spectral corner is rational. The physical
orientation uses the same integer columns normalized over the reals. -/
def coreCovRat (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ)
    (loads : Fin 3→ℚ) (l : Fin 3) : ℚ×ℚ×ℚ :=
  let i := l.succAbove 0
  let j := l.succAbove 1
  let w (k : Fin 3) : ℚ := T k 0
  let p (k : Fin 3) : ℚ := T k 1
  let v (k : Fin 3) : ℚ := T k 2
  let W : ℚ := columnSquareNorm T 0
  let P : ℚ := columnSquareNorm T 1
  let N : ℚ := columnSquareNorm T 2
  let D : ℚ := (coreMinor T l : ℚ)^2
  let A := q B.a.lo
  let u := loads i
  let z := loads j
  (W/(N*D)*(A*(p j*v i-p i*v j)^2+N*(p j^2*u+p i^2*z)),
   P/(N*D)*(A*(w i*v j-w j*v i)^2+N*(w j^2*u+w i^2*z)),
   W*P/(N*D)*(N*u*z+A*(v i^2*z+v j^2*u)))

def corePayRat (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (loads : Fin 3→ℚ) (l : Fin 3) : ℚ :=
  let b := q B.b.lo
  let a := b/q B.h.hi
  let α := q B.a.hi
  let (C,E,D) := coreCovRat B T loads l
  let W := b*C+a*E
  1+(a*b*(C+E)-α*W+(a+b-2*α)*D)/(a*b+W+D)

/-- Finite checks for a genuine orthogonal core and each of its three
square row blocks. -/
def coreCheckCorner (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (loads : Fin 3→ℚ) (K : ℤ) : Bool :=
  decide ((∀ j,0<columnSquareNorm T j) ∧
    (∀ j k : Fin 3,j≠k → ∑ i,T i j*T i k=0) ∧ (∀l,coreMinor T l≠0) ∧
    0<q B.b.lo ∧ 0<q B.h.hi ∧ q B.h.hi≤1 ∧
    0≤q B.a.lo ∧ (∀ l,0≤loads l) ∧ q B.a.hi≤q B.b.lo ∧
    (∀ l,q K≤corePayRat B T loads l))

def coreCheck (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) : Bool :=
  coreCheckCorner B T (coreGroupRat B) K && decide (q K≤q B.b.lo+q B.f.lo)

set_option maxHeartbeats 1000000 in
theorem coreCheck_corner (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (loads : Fin 3→ℚ) (K : ℤ)
    (chk : coreCheckCorner B T loads K=true) :
    let V := normalizedIntegralCore T
    let a : ℝ := (q B.b.lo:ℝ)/(q B.h.hi:ℝ)
    let b : ℝ := q B.b.lo
    let α : ℝ := q B.a.hi
    let A : ℝ := q B.a.lo
    let t : Fin 3→ℝ := fun i=>(loads i : ℝ)
    Orthogonal V ∧ ∀ l : Fin 3,
      let X := V.submatrix l.succAbove Fin.castSucc
      let w := fun i => V (l.succAbove i) (Fin.last 2)
      let C := X⁻¹*(A • vecMulVec w w+diagonal (t ∘ l.succAbove))*X⁻¹ᵀ
      X.det≠0 ∧ (q K:ℝ)≤1+fixedCoreMerit (diagonal ![a,b]) C α := by
  obtain ⟨N,G,M,bp,hp,h1,A0,t0,I,pay⟩ := of_decide_eq_true chk
  refine ⟨normalized_integral_core T N G,?_⟩
  intro l
  let w (i : Fin 2) : ℝ := T (l.succAbove i) 0
  let p (i : Fin 2) : ℝ := T (l.succAbove i) 1
  let v (i : Fin 2) : ℝ := T (l.succAbove i) 2
  let W : ℝ := columnSquareNorm T 0
  let P : ℝ := columnSquareNorm T 1
  let N' : ℝ := columnSquareNorm T 2
  let A : ℝ := q B.a.lo
  let t (i : Fin 2) : ℝ := loads (l.succAbove i)
  let X := normalizedCore w p W P
  let G' := coreCovariance v t N' A
  let C := X⁻¹*G'*X⁻¹ᵀ
  have wp : 0<W := by
    change 0<(columnSquareNorm T 0:ℝ)
    exact_mod_cast N 0
  have pp : 0<P := by
    change 0<(columnSquareNorm T 1:ℝ)
    exact_mod_cast N 1
  have vp : 0<N' := by
    change 0<(columnSquareNorm T 2:ℝ)
    exact_mod_cast N 2
  have mn : w 0*p 1-w 1*p 0≠0 := by
    have z : (coreMinor T l:ℝ)≠0 := by exact_mod_cast M l
    simpa only [coreMinor,Int.cast_sub,Int.cast_mul,w,p] using z
  obtain ⟨det,C0,C1,CD⟩ := fixed_core_entries (A:=A) w p v t wp pp vp mn
  have hx : (normalizedIntegralCore T).submatrix l.succAbove Fin.castSucc=X := by
    ext i j
    fin_cases j <;> rfl
  have hv (i : Fin 2) :
      normalizedIntegralCore T (l.succAbove i) (Fin.last 2)=v i/Real.sqrt N' := rfl
  simp only [hx,hv]
  change X.det≠0 ∧ (q K:ℝ)≤1+fixedCoreMerit _ C _
  refine ⟨det,?_⟩
  let a : ℝ := (q B.b.lo:ℝ)/(q B.h.hi:ℝ)
  let b : ℝ := q B.b.lo
  let α : ℝ := q B.a.hi
  have ap : 0<a := div_pos (by exact_mod_cast bp) (by exact_mod_cast hp)
  have bp' : 0<b := by
    change 0<(q B.b.lo:ℝ)
    exact_mod_cast bp
  have z : ∀i,0≤t i := by
    intro i
    change (0:ℝ)≤(loads (l.succAbove i):ℝ)
    exact_mod_cast t0 (l.succAbove i)
  have Gpsd : G'.PosSemidef := by
    let u : Matrix (Fin 2) (Fin 1) ℝ := fun i _=>v i/Real.sqrt N'
    have g : u*uᵀ=vecMulVec (fun i=>v i/Real.sqrt N') (fun i=>v i/Real.sqrt N') := by
      ext i j
      simp [u,Matrix.mul_apply,vecMulVec_apply]
    unfold G' coreCovariance
    rw [←g]
    exact ((posSemidef_self_mul_conjTranspose u).smul (by
      change 0≤(q B.a.lo:ℝ)
      exact_mod_cast A0)).add
      (posSemidef_diagonal_iff.mpr z)
  have cpd : C.PosSemidef := Gpsd.mul_mul_conjTranspose_same X⁻¹
  have f := two_head_correction_formula C a b α ap bp' cpd
  dsimp only at f
  have l0 : ((coreCovRat B T loads l).1:ℝ)=C 0 0 := by
    dsimp only [C,X,G']
    rw [C0]
    simp only [coreCovRat,coreMinor,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,
      Rat.cast_pow,Rat.cast_intCast,Int.cast_sub,Int.cast_mul,w,p,v,W,P,N',A,t]
  have l1 : ((coreCovRat B T loads l).2.1:ℝ)=C 1 1 := by
    dsimp only [C,X,G']
    rw [C1]
    simp only [coreCovRat,coreMinor,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,
      Rat.cast_pow,Rat.cast_intCast,Int.cast_sub,Int.cast_mul,w,p,v,W,P,N',A,t]
  have l2 : ((coreCovRat B T loads l).2.2:ℝ)=C.det := by
    dsimp only [C,X,G']
    rw [CD]
    simp only [coreCovRat,coreMinor,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,
      Rat.cast_pow,Rat.cast_intCast,Int.cast_sub,Int.cast_mul,w,p,v,W,P,N',A,t]
  have p' : (q K:ℝ)≤(corePayRat B T loads l:ℝ) := by exact_mod_cast pay l
  have cast : (corePayRat B T loads l:ℝ)=1+fixedCoreMerit (diagonal ![a,b]) C α := by
    unfold fixedCoreMerit
    rw [f,Matrix.trace_fin_two]
    unfold corePayRat
    push_cast
    rw [l0,l1,l2]
  exact p'.trans_eq cast

#print axioms coreCheck_corner

theorem coreCheck_physical (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ)
    (chk : coreCheck B T K=true)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (fit : fits B v) :
    (q K:ℝ)≤x v 2 := by
  obtain ⟨cor,repc⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨_,_,_,bp,hp,h1,A0,low,I,_⟩ := of_decide_eq_true cor
  have rep : q K≤q B.b.lo+q B.f.lo := of_decide_eq_true repc
  have t0 : 0≤q B.j.lo := low 0
  have t1 : 0≤q B.f.lo := low 1
  have c1 : 0<(q B.h.hi:ℝ) := by exact_mod_cast hp
  have c2 : (q B.h.hi:ℝ)≤1 := by exact_mod_cast h1
  have b0 : 0<(q B.b.lo:ℝ) := by exact_mod_cast bp
  have I' : (q B.a.hi:ℝ)≤q B.b.lo := by exact_mod_cast I
  have first : (q B.b.lo:ℝ)/(q B.h.hi:ℝ)≤v 0 := by
    refine (div_le_iff₀ c1).mpr ((rationalEndpoints _ _ fit.1).1.trans ?_)
    simpa only [mul_comm] using ((div_le_iff₀ (vp 0)).mp
      (rationalEndpoints _ _ fit.2.1).2)
  have G : (q B.b.lo:ℝ)≤(q B.b.lo:ℝ)/(q B.h.hi:ℝ) :=
    (le_div_iff₀ c1).mpr ((mul_le_mul_of_nonneg_left c2 b0.le).trans_eq (mul_one _))
  have tests := coreCheck_corner B T (coreGroupRat B) K cor
  have eq : (fun i=>(coreGroupRat B i:ℝ))=(![(q B.j.lo:ℝ),(q B.f.lo:ℝ),0] : Fin 3→ℝ) := by
    funext i
    fin_cases i <;> simp [coreGroupRat]
  dsimp only at tests
  rw [eq] at tests
  have H := FiveFixedCore.fixed_five_core_lower v vp ord mass
    (show 0≤(q B.a.lo:ℝ) by exact_mod_cast A0) (rationalEndpoints _ _ fit.2.2.1).1
    (rationalEndpoints _ _ fit.2.2.1).2 b0 (rationalEndpoints _ _ fit.1).1
    (div_pos b0 c1) first (I'.trans G) I'
    (show 0≤(q B.j.lo:ℝ) by exact_mod_cast t0) (rationalEndpoints _ _ fit.2.2.2.1).1
    (show 0≤(q B.f.lo:ℝ) by exact_mod_cast t1) (rationalEndpoints _ _ fit.2.2.2.2).1
    (normalizedIntegralCore T) tests.1 (fun l=>(tests.2 l).1) (fun l=>(tests.2 l).2)
  apply le_trans _ H
  exact le_min (by exact_mod_cast rep) le_rfl

#print axioms coreCheck_physical
end
end VolumePaper.PairEnd.FiveSpectral
