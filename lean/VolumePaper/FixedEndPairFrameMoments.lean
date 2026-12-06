import VolumePaper.Planar
import VolumePaper.PairEndOccupancy

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar Finset
open scoped BigOperators
set_option maxHeartbeats 1200000

/- The rotation and Gram expansion here follow the private intermediate
lemmas in the frozen Planar.lean. Keeping the square in that calculation
gives the leverage remainder needed to control individual rows. -/
private theorem mass_lin {n : ℕ} (f g : Fin n → ℝ) (a b : ℝ) :
    mass (fun i => a*f i+b*g i) = a*mass f+b*mass g := by
  simp [mass, sum_add_distrib, mul_sum]

private theorem inner_lin {n : ℕ} (f g h : Fin n → ℝ) (a b : ℝ) :
    inner f (fun i => a*g i+b*h i) = a*inner f g+b*inner f h := by
  unfold inner
  simp_rw [show ∀ i, f i*(a*g i+b*h i)=a*(f i*g i)+b*(f i*h i) by intro; ring,
    sum_add_distrib, ← mul_sum]

private theorem polar (A B : ℝ) : ∃ c s : ℝ, c^2+s^2=1 ∧ -s*A+c*B=0 := by
  by_cases h : A^2+B^2=0
  · have hB : B=0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    exact ⟨1, 0, by ring, by simp [hB]⟩
  · have hp : 0 < A^2+B^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    let z := Real.sqrt (A^2+B^2)
    have hz : z ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
    have hzz : z^2=A^2+B^2 := Real.sq_sqrt hp.le
    exact ⟨A/z, B/z, by field_simp; nlinarith, by field_simp; ring⟩

private theorem gramMoment {n : ℕ} (r x y : Fin n → ℝ) :
    (∑ i, ∑ j, (r i*r j-x i*x j-y i*y j)^2) =
    (inner r r)^2 -2*(inner r x)^2 -2*(inner r y)^2+
    (inner x x)^2 +2*(inner x y)^2+(inner y y)^2 := by
  have h (i j : Fin n) : (r i*r j-x i*x j-y i*y j)^2 =
      (r i*r i)*(r j*r j)-2*((r i*x i)*(r j*x j))-2*((r i*y i)*(r j*y j))+
      (x i*x i)*(x j*x j)+2*((x i*y i)*(x j*y j))+(y i*y i)*(y j*y j) := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp_rw [← sum_mul]
  simp only [inner, sq]


/-- Fourth moment with the full leverage remainder. The sum of squared
minors is over all ordered pairs, so each unordered pair occurs twice. -/
theorem planar_fourth_remainder {n : ℕ} (hn : 0<n) (u v : Fin n→ℝ)
    (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0) :
    2*(n:ℝ)*inner (lev u v) (lev u v)-2 ≤
      (n:ℝ)^2 * (∑i,∑j,(minor u v i j)^2) := by
  let r := lev u v
  let X := fun i => u i^2-v i^2
  let Y := fun i => 2*(u i*v i)
  have hR : mass r=2 := by simpa [r,lev,mass,sq,sum_add_distrib,inner] using
      (show inner u u+inner v v=2 by rw [hu,hv]; norm_num)
  have hX : mass X=0 := by simpa [X,mass,sq,sum_sub_distrib,inner] using
      (show inner u u-inner v v=0 by rw [hu,hv]; ring)
  have hY : mass Y=0 := by simpa [Y,mass,inner,mul_sum] using
      (show 2*inner u v=0 by rw [huv]; ring)
  obtain ⟨c,s,hcs,hort⟩ := polar (inner r X) (inner r Y)
  let x := fun i => c*X i+s*Y i
  let y := fun i => (-s)*X i+c*Y i
  have hx : mass x=0 := by rw [show mass x=_ from mass_lin X Y c s,hX,hY]; ring
  have hry : inner r y=0 := by rw [show inner r y=_ from inner_lin r X Y (-s) c]; exact hort
  have rot (i j : Fin n) : x i*x j+y i*y j=(X i*X j+Y i*Y j) := by
    calc
      _ = (c^2+s^2)*(X i*X j+Y i*Y j) := by dsimp [x,y]; ring
      _ = _ := by rw [hcs,one_mul]
  have pair (i j : Fin n) : r i*r j-x i*x j-y i*y j=2*minor u v i j := by
    rw [sub_sub,rot]; dsimp [r,lev,X,Y,minor]; ring
  have norm : inner r r=inner x x+inner y y := by
    unfold inner
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [rot]
    dsimp [r,lev,X,Y]; ring
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c0 : ℝ := 2/n
  have hc0 : c0*(n:ℝ)=2 := by dsimp [c0]; field_simp
  have cent : inner (fun i => r i-c0) x=inner r x := by
    simp only [inner,sub_mul,sum_sub_distrib,← mul_sum]
    change inner r x - c0*mass x=inner r x
    rw [hx]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => r i-c0) x
  have centNorm : (∑ i, (r i-c0)^2) = inner r r-2*c0 := by
    simp_rw [show ∀ i, (r i-c0)^2=r i*r i-2*c0*r i+c0^2 by intro; ring,
      sum_add_distrib,sum_sub_distrib,← mul_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change inner r r-2*c0*mass r+n*c0^2=_
    rw [hR]
    nlinarith [congrArg (fun z : ℝ => z*c0) hc0]
  have cs' : (inner r x)^2 ≤ (inner r r-2*c0)*inner x x := by
    rw [← cent]
    rw [← centNorm]
    simpa only [inner,sq] using cs
  have sqsum : 0 ≤ inner r r-2*c0 := by
    rw [← centNorm]; exact sum_nonneg (fun i _ => sq_nonneg _)
  have gm := gramMoment r x y
  simp_rw [pair, mul_pow, ← mul_sum] at gm
  rw [hry] at gm
  have key : 4*(∑ i, ∑ j, minor u v i j ^ 2) ≥
      2*(inner y y)^2+4*c0*inner x x := by
    rw [norm] at cs' gm
    nlinarith [sq_nonneg (inner x y)]
  have scalar : 0 ≤ (inner y y-c0)^2 := sq_nonneg _
  have cpos : 0 ≤ c0 := by dsimp [c0]; positivity
  have stronger : 4*c0*inner r r-2*c0^2 ≤ 4*(∑ i,∑ j,(minor u v i j)^2) := by
    rw [norm]
    nlinarith only [key,scalar]
  dsimp [c0] at stronger
  field_simp [hn'.ne'] at stronger
  nlinarith only [stronger]

/-- All normalized rows of a planar frame satisfying the physical
pair lower bound G obey a single explicit leverage-variance estimate. -/
theorem frame_leverage_variance {n : ℕ} (hn : 0<n) (u v : Fin n→ℝ)
    (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0)
    (G : ℝ) (gp : 1<G)
    (pairs : ∀i j,(n:ℝ)*G*minor u v i j≤lev u v i+lev u v j) :
    4*(G-1)*(∑i,((n:ℝ)*lev u v i/2-1)^2) ≤ (n:ℝ)*(4-3*G) := by
  let N : ℝ := n
  let r := lev u v
  let w := minor u v
  let S := inner r r
  let A := ∑i,∑j,(w i j)^2
  have np : 0<N := by dsimp [N]; exact_mod_cast hn
  have massR : mass r=2 := by
    simpa [r,lev,mass,sq,sum_add_distrib,inner] using (show inner u u+inner v v=2 by rw [hu,hv]; norm_num)
  have rows (i) : (∑j,w i j)=r i := row_mass u v hu hv huv i
  have L : (∑i,∑j,r i*w i j)=S := by simp_rw [←mul_sum,rows]; rfl
  have sym (i j) : w j i=w i j := by dsimp [w,minor]; ring
  have R : (∑i,∑j,r j*w i j)=S := by rw [sum_comm]; simpa only [sym] using L
  have sumBound : N*G*A≤2*S := by
    have P (i j) : N*G*(w i j)^2≤r i*w i j+r j*w i j := by
      have p := mul_le_mul_of_nonneg_right (pairs i j) (show 0≤w i j by exact sq_nonneg _)
      dsimp [r,w,N]
      nlinarith only [p]
    have P' := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => P i j))
    simp_rw [sum_add_distrib,←mul_sum] at P'
    rw [R] at P'
    simp_rw [rows] at P'
    change N*G*A ≤ S+S at P'
    linarith only [P']
  have rema : 2*N*S-2≤N^2*A := planar_fourth_remainder hn u v hu hv huv
  have var : (∑i,(N*r i/2-1)^2)=(N^2*S/4-N) := by
    simp_rw [show ∀i,(N*r i/2-1)^2=(N^2/4)*(r i*r i)-N*r i+1 by intro; ring,
      sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change N^2/4*S-N*mass r+N=_
    rw [massR]
    ring
  change 4*(G-1)*(∑i,(N*r i/2-1)^2) ≤ N*(4-3*G)
  rw [var]
  have weighted := mul_le_mul_of_nonneg_left rema (show 0≤G by linarith)
  have bounded := mul_le_mul_of_nonneg_left sumBound np.le
  have small : (G-1)*N*S ≤ G := by nlinarith only [weighted,bounded]
  nlinarith only [mul_le_mul_of_nonneg_left small np.le]

/-- The exact quadratic gap of an unbalanced three-bin comparison. -/
theorem occupancy_root_deficit {h p : ℝ} (hp : 0<h) (pp : 0<p) (mass : 2*h+p=1) :
    let x := PairEnd.occupancyRoot h p
    (1/3-x)*(1/3+x+p)=(p-1/3)^2 ∧ 0≤1/3-x ∧ 1/3-x≤3*(p-1/3)^2 := by
  let x := PairEnd.occupancyRoot h p
  have xp : 0<x := (PairEnd.occupancy_spec hp pp).1
  have root : x^2+p*x-2*h*p=0 := by
    dsimp [x,PairEnd.occupancyRoot]
    nlinarith only [Real.sq_sqrt (show 0≤p^2+8*h*p by positivity)]
  have eq : (1/3-x)*(1/3+x+p)=(p-1/3)^2 := by
    nlinarith only [root,congrArg (fun z : ℝ => z*p) mass]
  have pos : 0<1/3+x+p := by positivity
  have non : 0≤1/3-x := nonneg_of_mul_nonneg_left (eq.symm ▸ sq_nonneg _) pos
  exact ⟨eq,non,by nlinarith only [eq,mul_nonneg non (add_nonneg xp.le pp.le)]⟩

end VolumePaper.FixedEnd.PairLocal

