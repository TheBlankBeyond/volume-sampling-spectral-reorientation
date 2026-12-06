import VolumePaper.FixedEndPairFramePhases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace VolumePaper.FixedEnd.PairLocal
open Finset Real
open scoped Real BigOperators
noncomputable section

/-- Taylor's one-sided cubic bound, obtained by integrating the global
quadratic supporting bound for cosine. -/
theorem sine_cubic_floor {x : ℝ} (hx : 0≤x) : x-x^3/6≤sin x := by
  let f (z : ℝ) := sin z-z+z^3/6
  have D (z : ℝ) : HasDerivAt f (cos z-1+3*z^2/6) z := by
    simpa [f] using (((Real.hasDerivAt_sin z).sub (hasDerivAt_id z)).add (((hasDerivAt_id z).pow 3).div_const 6))
  have mono : Monotone f := monotone_of_deriv_nonneg (fun z => (D z).differentiableAt) (fun z => by
    rw [(D z).deriv]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=z)])
  have q := mono hx
  dsimp [f] at q
  rw [Real.sin_zero] at q
  linarith only [q]

theorem chord_floor {a b δ : ℝ} (bound : |a-b|≤δ) :
    (1-δ^2/24)*|a-b|≤2*|sin ((a-b)/2)| := by
  let z := |a-b|/2
  have zp : 0≤z := by dsimp [z]; positivity
  have hp := sine_cubic_floor zp
  have sq : |a-b|^2≤δ^2 := by gcongr
  have cubic := mul_le_mul_of_nonneg_right sq (abs_nonneg (a-b))
  have absSin : |sin ((a-b)/2)|=|sin z| := by
    rcases le_total 0 (a-b) with pos|neg
    · simp [z,abs_of_nonneg pos]
    · rw [show z=-((a-b)/2) by dsimp [z]; rw [abs_of_nonpos neg]; ring,Real.sin_neg,abs_neg]
  rw [absSin]
  dsimp [z] at hp
  nlinarith only [hp,cubic,le_abs_self (sin z)]

/-- Expected scalar slack against one nonempty group. -/
def groupSlack {ι : Type*} [Fintype ι] (G α v : ℝ) (p θ q : ι→ℝ) :=
  ∑i,p i*(v+q i-G*(1-cos (α-θ i)))

private theorem slack_difference {ι : Type*} [Fintype ι] (G a b u v : ℝ) (p θ q : ι→ℝ)
    (p1 : ∑i,p i=1) :
    groupSlack G a u p θ q-groupSlack G b v p θ q =
      u-v+(2*G*sin ((a-b)/2))*(∑i,p i*sin (θ i-(a+b)/2)) := by
  have cs (z : ℝ) : cos (a-z)-cos (b-z)=2*sin ((a-b)/2)*sin (z-(a+b)/2) := by
    rw [Real.cos_sub_cos,show ((a-z)+(b-z))/2=-(z-(a+b)/2) by ring,
      show ((a-z)-(b-z))/2=(a-b)/2 by ring,Real.sin_neg]
    ring
  unfold groupSlack
  rw [←sum_sub_distrib]
  have each i : p i*(u+q i-G*(1-cos (a-θ i)))-p i*(v+q i-G*(1-cos (b-θ i))) =
      (u-v)*p i+(2*G*sin ((a-b)/2))*(p i*sin (θ i-(a+b)/2)) := by
    nlinarith only [congrArg (fun z : ℝ => z*(G*p i)) (cs (θ i))]
  simp_rw [each,sum_add_distrib,←mul_sum,p1,mul_one]

/-- Two opposite signed projections give the full tangent coefficient
in the subtraction of the two original mean slacks. -/
theorem signed_tangent_slack {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G a b u v σ δ : ℝ) (G0 : 0≤G) (σ0 : 0≤σ) (diam : |a-b|≤δ)
    (p θ q : ι→ℝ) (P ψ Q : κ→ℝ) (p1 : ∑i,p i=1) (P1 : ∑i,P i=1)
    (p0 : ∀i,0≤p i) (P0 : ∀i,0≤P i)
    (pos : ∀i,σ≤sin (θ i-(a+b)/2)) (neg : ∀i,sin (ψ i-(a+b)/2)≤-σ) :
    (2*G*σ*(1-δ^2/24))*|a-b| ≤
      |(groupSlack G a u p θ q-groupSlack G b v p θ q)-
       (groupSlack G a u P ψ Q-groupSlack G b v P ψ Q)| := by
  let A := ∑i,p i*sin (θ i-(a+b)/2)
  let B := ∑i,P i*sin (ψ i-(a+b)/2)
  have Ap : σ≤A := by
    have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (pos i) (p0 i))
    simpa only [←sum_mul,p1,one_mul] using z
  have Bn : B≤-σ := by
    have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (neg i) (P0 i))
    simpa only [←sum_mul,P1,one_mul] using z
  rw [slack_difference _ _ _ _ _ _ _ _ p1,slack_difference _ _ _ _ _ _ _ _ P1]
  change _≤|(u-v+2*G*sin ((a-b)/2)*A)-(u-v+2*G*sin ((a-b)/2)*B)|
  rw [show (u-v+2*G*sin ((a-b)/2)*A)-(u-v+2*G*sin ((a-b)/2)*B)=
    (2*G)*(sin ((a-b)/2)*(A-B)) by ring]
  simp only [abs_mul,abs_of_nonneg G0,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (by linarith only [Ap,Bn,σ0] : 0≤A-B)]
  have left := mul_le_mul_of_nonneg_left (chord_floor diam) (show 0≤2*G*σ by positivity)
  have right := mul_le_mul_of_nonneg_left (show 2*σ≤A-B by linarith only [Ap,Bn]) (show 0≤2*G*|sin ((a-b)/2)| by positivity)
  nlinarith only [left,right]

private theorem three_sum {g h l : Fin 3} (gh : g≠h) (gl : g≠l) (hl : h≠l)
    (f : Fin 3→ℝ) : ∑i,f i=f g+f h+f l := by
  have inj : Function.Injective (![g,h,l] : Fin 3→Fin 3) := by
    intro i j e; fin_cases i <;> fin_cases j <;> simp_all [ne_comm]
  let E := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  rw [←E.sum_comp,Fin.sum_univ_three]
  rfl

/-- Sharp mass bounds from the signed sine law, allowing any norm loss
between z and one in each original weighted group mean. -/
theorem group_mass_sine_law (α r φ : Fin 3→ℝ) (z σ : ℝ) (zp : 0<z) (σp : 0<σ)
    (αp : ∀i,0<α i) (mass : ∑i,α i=1) (rl : ∀i,z≤r i) (ru : ∀i,r i≤1)
    (C : ∑i,(α i*r i)*cos (φ i)=0) (S : ∑i,(α i*r i)*sin (φ i)=0)
    (sinLower : ∀i j,i≠j → σ≤|sin (φ i-φ j)|) (g : Fin 3) :
    σ*z/(2+σ*z)≤α g ∧ α g≤1/(1+2*σ*z) := by
  have ratio (i j : Fin 3) (ij : i≠j) : σ*z*α i≤α j := by
    obtain ⟨l,il,jl⟩ : ∃l : Fin 3,i≠l ∧ j≠l := by
      fin_cases i <;> fin_cases j <;> first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
    have proj : (∑k,(α k*r k)*sin (φ k-φ l))=0 := by
      simp_rw [Real.sin_sub,mul_sub,←mul_assoc,sum_sub_distrib,←sum_mul,C,S]; ring
    rw [three_sum ij il jl,sub_self,Real.sin_zero,mul_zero,add_zero] at proj
    have eq : (α i*r i)*|sin (φ i-φ l)|=(α j*r j)*|sin (φ j-φ l)| := by
      have same : (α i*r i)*sin (φ i-φ l)=-((α j*r j)*sin (φ j-φ l)) := by linarith only [proj]
      simpa [abs_mul,abs_of_nonneg (αp i).le,abs_of_nonneg (αp j).le,abs_of_nonneg (zp.le.trans (rl i)),abs_of_nonneg (zp.le.trans (rl j))] using congrArg abs same
    calc
      _ ≤ (α i*r i)*|sin (φ i-φ l)| := by
        calc
          _=(α i*z)*σ := by ring
          _≤_ := mul_le_mul (mul_le_mul_of_nonneg_left (rl i) (αp i).le) (sinLower i l il) σp.le
            (mul_nonneg (αp i).le (zp.le.trans (rl i)))
      _ = _ := eq
      _ ≤ α j*1 := by
        apply mul_le_mul _ (Real.abs_sin_le_one _) (abs_nonneg _) (αp j).le
        exact (mul_le_mul_of_nonneg_left (ru j) (αp j).le).trans_eq (mul_one _)
      _=α j := mul_one _
  obtain ⟨h,l,gh,gl,hl⟩ : ∃h l : Fin 3,g≠h ∧ g≠l ∧ h≠l := by
    fin_cases g <;> first | exact ⟨1,2,by decide,by decide,by decide⟩ | exact ⟨0,2,by decide,by decide,by decide⟩ | exact ⟨0,1,by decide,by decide,by decide⟩
  rw [three_sum gh gl hl] at mass
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [ratio h g gh.symm,ratio l g gl.symm,congrArg (fun x : ℝ => x*(σ*z)) mass]
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [ratio g h gh,ratio g l gl,mass]

/-- The centered original group means satisfy stronger sine-law bounds
without any separate lower estimate for their lengths. A directed
cross-sine bound supplies the hypothesis through mean_direction_wedge. -/
theorem group_mass_from_wedges (α X Y : Fin 3→ℝ) (σ : ℝ) (s0 : 0<σ)
    (αp : ∀i,0≤α i) (sum : ∑i,α i=1) (C : ∑i,α i*X i=0) (S : ∑i,α i*Y i=0)
    (bounds : ∀i j,i≠j → σ≤|X i*Y j-Y i*X j| ∧ |X i*Y j-Y i*X j|≤1) (g : Fin 3) :
    σ/(2+σ)≤α g ∧ α g≤1/(1+2*σ) := by
  let W (i j : Fin 3) := X i*Y j-Y i*X j
  have col (l : Fin 3) : ∑i,α i*W i l=0 := by
    simp_rw [show ∀i,α i*W i l=(α i*X i)*Y l-(α i*Y i)*X l by intro; dsimp [W]; ring,
      sum_sub_distrib,←sum_mul,C,S]; ring
  have ratio (i j : Fin 3) (ij : i≠j) : σ*α i≤α j := by
    obtain ⟨l,il,jl⟩ : ∃l : Fin 3,i≠l ∧ j≠l := by
      fin_cases i <;> fin_cases j <;> first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
    have p := col l
    rw [three_sum ij il jl,show W l l=0 by dsimp [W]; ring,mul_zero,add_zero] at p
    have eq : α i*|W i l|=α j*|W j l| := by
      have h : α i*W i l=-(α j*W j l) := by linarith only [p]
      simpa [abs_mul,abs_of_nonneg (αp i),abs_of_nonneg (αp j)] using congrArg abs h
    calc
      _ = α i*σ := mul_comm _ _
      _ ≤ α i*|W i l| := mul_le_mul_of_nonneg_left (bounds i l il).1 (αp i)
      _ = _ := eq
      _ ≤ α j*1 := mul_le_mul_of_nonneg_left (bounds j l jl).2 (αp j)
      _ = _ := mul_one _
  obtain ⟨h,l,gh,gl,hl⟩ : ∃h l : Fin 3,g≠h ∧ g≠l ∧ h≠l := by
    fin_cases g <;> first | exact ⟨1,2,by decide,by decide,by decide⟩ | exact ⟨0,2,by decide,by decide,by decide⟩ | exact ⟨0,1,by decide,by decide,by decide⟩
  rw [three_sum gh gl hl] at sum
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith only [ratio h g gh.symm,ratio l g gl.symm,congrArg (fun x : ℝ => x*σ) sum]
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [ratio g h gh,ratio g l gl,sum]

end
end VolumePaper.FixedEnd.PairLocal

