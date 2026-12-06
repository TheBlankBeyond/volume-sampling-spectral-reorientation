import VolumePaper.PairEndWorst
import VolumePaper.PairEndInverseTheorem
import VolumePaper.FixedEndPairLocalSlack

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.PairEnd
open scoped BigOperators

/-- Pointwise strict pair merits in a single physical orientation give a
strict inequality for the original inverse pair ratio, including its orbit
optimization and its actual volume-sampling mean. -/
theorem physical_inverse_pair_strict {k : ℕ} (w : Fin (k+2)→ℝ)
    (wp : ∀i,0<w i) (sum : ∑i,w i=1) (O : Square (k+2)) (ho : Orthogonal O)
    (θ : ℝ) (merit : ∀ i j : Fin (k+2),i≠j →
      let D := ((k+2:ℕ):ℝ) • orientation w O
      θ*(D i i*D j j-(D i j)^2)<elementary w 2*(D i i+D j j)) :
    ((k+2:ℕ):ℝ)*θ/((k:ℝ)+1)<rho (fun i => (w i)⁻¹) k := by
  let n : ℝ := (k+2:ℕ)
  let D := n • orientation w O
  let X := x (fun i => (w i)⁻¹) k
  let e := elementary w 2
  have np : 0<n := by dsimp [n]; positivity
  have ep : 0<e := universal_elementary_positive (by omega) w wp
  obtain ⟨i,j,ne,W⟩ := physical_worst_pair w wp O ho
  obtain ⟨xp,_,_,upper⟩ := W n np
  have sym : orientation w O j i=orientation w O i j := by simpa using (orientation_posDef w wp O ho).isHermitian.apply i j
  let f : Fin 2→Fin (k+2) := ![i,j]
  have inj : Function.Injective f := by intro a b; fin_cases a <;> fin_cases b <;> simp [f,ne,ne.symm]
  have pd := ((orientation_posDef w wp O ho).submatrix inj).det_pos
  rw [Matrix.det_fin_two] at pd
  change 0<orientation w O i i*orientation w O j j-orientation w O i j*orientation w O j i at pd
  rw [sym,←sq] at pd
  have dp : 0<D i i*D j j-(D i j)^2 := by
    change 0<(n*_)*(n*_)-(n*_)^2
    nlinarith only [mul_pos (sq_pos_of_pos np) pd]
  change D i i+D j j≤X/n*(D i i*D j j-(D i j)^2) at upper
  have lower : θ*(D i i*D j j-(D i j)^2)<e*(D i i+D j j) := merit i j ne
  have E := lower.trans_le (mul_le_mul_of_nonneg_left upper ep.le)
  have val : θ<e*(X/n) := (mul_lt_mul_iff_of_pos_right dp).mp (by simpa only [mul_assoc] using E)
  rw [rho,ExpansionPairs.inverse_pair_mean w wp sum,div_div_eq_mul_div]
  change n*θ/((k:ℝ)+1)<X*e/((k:ℝ)+1)
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  calc
    n*θ<n*(e*(X/n)) := mul_lt_mul_of_pos_left val np
    _=X*e := by field_simp

/-- Exact conversion of the cross-group trace and determinant to the
balanced occupancy normalization. -/
theorem cross_scaled_merit {N Ng Nh e θ pi pj di dj ni nj Cx Dii Djj Dij : ℝ}
    (Ngp : 0<Ng) (Nhp : 0<Nh) (n : 0<N) (piDef : pi=Ng/N) (pjDef : pj=Nh/N)
    (ii : Ng*Dii=di+ni) (jj : Nh*Djj=dj+nj)
    (ij : Real.sqrt Ng*Real.sqrt Nh*Dij=Cx)
    (hh : θ*((di*dj-Cx^2)+dj*ni+di*nj+ni*nj)<e*((pi*dj+pj*di)+pj*ni+pi*nj)) :
    θ*((N*Dii)*(N*Djj)-(N*Dij)^2)<e*(N*Dii+N*Djj) := by
  have sqij : Ng*Nh*Dij^2=Cx^2 := by
    rw [←ij,mul_pow,mul_pow,Real.sq_sqrt Ngp.le,Real.sq_sqrt Nhp.le]
  rw [piDef,pjDef,show di=Ng*Dii-ni by linarith,show dj=Nh*Djj-nj by linarith,←sqij] at hh
  field_simp [n.ne'] at hh
  apply (mul_lt_mul_iff_of_pos_left (mul_pos Ngp Nhp)).mp
  nlinarith only [mul_lt_mul_of_pos_left hh n]

/-- A same-group pair has a rank-one signal. The small diagonal noise
makes its scaled determinant uniformly smaller than its trace merit. -/
theorem same_scaled_merit {N Ng e θ p d ni nj u Dii Djj Dij : ℝ}
    (Ngp : 0<Ng) (n : 0<N) (pDef : p=Ng/N) (ep : 1/16≤e*p)
    (dl : 1/4≤d) (dh : d≤1/2) (θl : 0≤θ) (θh : θ≤1)
    (ni0 : 0≤ni) (nj0 : 0≤nj) (ni1 : ni≤1/100) (nj1 : nj≤1/100)
    (uu : |u|≤(ni+nj)/2) (ii : Ng*Dii=d+ni) (jj : Ng*Djj=d+nj)
    (ij : Ng*Dij=d+u) :
    θ*((N*Dii)*(N*Djj)-(N*Dij)^2)<e*(N*Dii+N*Djj) := by
  have noise : ni*nj≤(1/100:ℝ)*(1/100) := mul_le_mul ni1 nj1 nj0 (by norm_num)
  have ulo := (abs_le.mp uu).1
  have prod : (d+ni)*(d+nj)-(d+u)^2≤(201/10000:ℝ) := by
    have ub := mul_le_mul_of_nonneg_left (show ni+nj-2*u≤4/100 by linarith) (show 0≤d by linarith)
    nlinarith only [ub,dh,noise,sq_nonneg u]
  have bound := (mul_le_mul_of_nonneg_left prod θl).trans (mul_le_mul_of_nonneg_right θh (by norm_num))
  have lo := mul_le_mul_of_nonneg_right ep (show 0≤2*d+ni+nj by linarith)
  have s : θ*((d+ni)*(d+nj)-(d+u)^2)<e*p*(2*d+ni+nj) := by
    nlinarith only [bound,lo,dl,ni0,nj0]
  rw [pDef,show 2*d+ni+nj=Ng*(Dii+Djj) by linarith only [ii,jj],←ii,←jj,←ij] at s
  field_simp [n.ne'] at s
  nlinarith only [mul_lt_mul_of_pos_left s n]

end VolumePaper.FixedEnd.PairLocal

