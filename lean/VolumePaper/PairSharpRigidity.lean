import VolumePaper.Planar

namespace VolumePlanar
open Finset
set_option maxHeartbeats 1000000

/-- Equality in the physical positive-contrast bound fixes every leverage,
every nonzero squared area, and the number of rows on every projective line. -/
theorem pair_equality_invariants {n : ℕ} (hn : 0<n) (u v : Fin n → ℝ)
    (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0)
    (t : ℝ) (ht : 0<t)
    (hopt : ∀ i j, i ≠ j →
      (2*(n:ℝ)^2*t+4*n)/((n:ℝ)^2*t^2+4*n*t+3) ≤
      (2*t+lev u v i+lev u v j)/(t^2+t*(lev u v i+lev u v j)+minor u v i j)) :
    (∀ i, lev u v i=2/n) ∧
    (∀ i j, minor u v i j = 0 ∨ minor u v i j = 3/(n:ℝ)^2) ∧
    (∀ i, 3*(Finset.univ.filter (fun j => minor u v i j = 0)).card = n) ∧ 3 ∣ n := by
  classical
  let N : ℝ := n
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  let r := lev u v
  let w := minor u v
  let S := inner r r
  let A : ℝ := ∑ i, ∑ j, w i j ^ 2
  let P := N^2*t^2+4*N*t+3
  let B := 2*N^2*t+4*N
  have hp : 0<P := by dsimp [P]; positivity
  have hw (i j) : 0 ≤ w i j := sq_nonneg _
  have hmass : mass r=2 := by simpa [r,lev,mass,sq,sum_add_distrib,inner] using
      (show inner u u+inner v v=2 by rw [hu,hv]; norm_num)
  have wr (i) : (∑ j, w i j)=r i := row_mass u v hu hv huv i
  have wsum : (∑ i, ∑ j, w i j) = 2 := by simp_rw [wr]; exact hmass
  have sr : (∑ i, ∑ j, r i * w i j) = S := by simp_rw [← mul_sum,wr]; rfl
  have symmetry (i j) : w j i=w i j := by dsimp [w,minor]; ring
  have sc : (∑ i, ∑ j, r j*w i j) = S := by
    rw [sum_comm]; simpa only [symmetry] using sr
  have fm : 3*S ≤ 2*N*A := fourthMoment hn u v hu hv huv
  have spread : 4 ≤ N*S := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) r
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    change (mass r)^2 ≤ N*∑ i, r i ^2 at hh
    rw [hmass] at hh
    norm_num [S,inner,sq] at hh ⊢; exact hh
  let W := fun i j => w i j*((2*t+r i+r j)*P-B*(t^2+t*(r i+r j)+w i j))
  have formula : (∑ i, ∑ j, W i j) =
      (2*t*P-B*t^2)*2 + (P-B*t)*S + (P-B*t)*S - B*A := by
    have hh (i j) : W i j=(2*t*P-B*t^2)*w i j+
        (P-B*t)*(r i*w i j)+(P-B*t)*(r j*w i j)-B*w i j^2 := by dsimp [W]; ring
    simp_rw [hh,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [wsum,sc]; simp_rw [wr]; rfl
  have non (i j) : 0 ≤ W i j := by
    by_cases hij : i=j
    · subst j; simp [W,w,minor,mul_comm]
    have hr (k) : 0 ≤ r k := by dsimp [r,lev]; positivity
    have hd : 0 < t^2+t*(r i+r j)+w i j :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht)
        (mul_nonneg ht.le (add_nonneg (hr i) (hr j)))) (hw i j)
    have h := (div_le_div_iff₀ hp hd).mp (hopt i j hij)
    exact mul_nonneg (hw i j) (sub_nonneg.mpr h)
  have sumNon : 0 ≤ ∑ i, ∑ j, W i j := sum_nonneg (fun i _ => sum_nonneg (fun j _ => non i j))
  have sum_id : (∑ i, ∑ j, W i j) =
      -((2*N*t+4)/2)*(2*N*A-3*S) - (t*(2*N*t+3))*(N*S-4) := by
    rw [formula]; dsimp [P,B]; ring
  have first : 0 ≤ ((2*N*t+4)/2)*(2*N*A-3*S) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr fm)
  have second : 0 < t*(2*N*t+3) := by positivity
  rw [sum_id] at sumNon
  have flat : N*S=4 := by
    by_contra h
    have hpos := mul_pos second (sub_pos.mpr (lt_of_le_of_ne spread (Ne.symm h)))
    linarith
  have zsum : (∑ i, ∑ j, W i j)=0 := by rw [sum_id,flat]; rw [flat] at sumNon; linarith
  have zero (i j) : W i j=0 := by
    have hj := single_le_sum (f:=fun l => W i l) (fun l _ => non i l) (mem_univ j)
    have hi := single_le_sum (f:=fun l => ∑ l', W l l')
      (fun l _ => sum_nonneg (fun l' _ => non l l')) (mem_univ i)
    linarith [non i j]
  have center : (∑ i, (N*r i-2)^2)=0 := by
    simp_rw [show ∀ i, (N*r i-2)^2=N^2*(r i*r i)-4*N*r i+4 by intro; ring,
      sum_add_distrib,sum_sub_distrib,← mul_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change N^2*S-4*N*mass r+N*4=0
    rw [hmass]; nlinarith only [congrArg (fun z:ℝ => N*z) flat]
  have norms (i) : r i=2/N := by
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (N*r j-2))).mp center i (mem_univ i)
    apply (eq_div_iff hN.ne').2
    nlinarith
  have areas (i j) : w i j = 0 ∨ w i j = 3/N^2 := by
    by_cases h : w i j=0
    · exact Or.inl h
    have zz := zero i j
    dsimp [W] at zz
    have hz := (mul_eq_zero.mp zz).resolve_left h
    rw [norms,norms] at hz
    have hB : B ≠ 0 := ne_of_gt (by dsimp [B]; positivity)
    apply Or.inr
    apply (eq_div_iff (pow_ne_zero 2 hN.ne')).2
    have alg : (2*t+2/N+2/N)*P-B*(t^2+t*(2/N+2/N)+w i j) =
        (B/N^2)*(3-w i j*N^2) := by dsimp [P,B]; field_simp; ring
    rw [alg] at hz
    linarith [(mul_eq_zero.mp hz).resolve_left (div_ne_zero hB (pow_ne_zero 2 hN.ne'))]
  have counts (i : Fin n) : 3*(univ.filter (fun j => w i j=0)).card=n := by
    let T := univ.filter (fun j => w i j ≠ 0)
    have sm : (∑ j, w i j) = (T.card : ℝ)*(3/N^2) := by
      have hfun j : w i j = if w i j ≠ 0 then 3/N^2 else 0 := by
        split_ifs with h
        · exact (areas i j).resolve_left h
        · simpa using h
      calc
        _ = ∑ j, if w i j ≠ 0 then 3/N^2 else 0 := sum_congr rfl (fun j _ => hfun j)
        _ = _ := by rw [← sum_filter]; simp [T]
    rw [wr,norms] at sm
    field_simp [hN.ne'] at sm
    have cc : (T.card:ℝ)*3=2*N := by nlinarith only [sm]
    have ccn : T.card*3=2*n := by dsimp [N] at cc; exact_mod_cast cc
    have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun j => w i j=0)
    simp only [card_univ,Fintype.card_fin] at split
    dsimp [T] at ccn
    omega
  exact ⟨norms,areas,counts,⟨_,(counts ⟨0,hn⟩).symm⟩⟩

end VolumePlanar
