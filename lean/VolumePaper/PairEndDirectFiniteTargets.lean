import VolumePaper.PairEndDirectCompactIntegration
import VolumePaper.PairEndOnsetCover

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

/-- The largest atom and the onset each bound the reciprocal tail count. -/
theorem finite_cap_covers_padded_tail {m N : ℕ} (hm : 22≤N) (size : m+2≤N)
    (v : Fin (2+(m+2))→ℝ) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (insideB : inside B (spectralPoint v)) :
    1/(N:ℝ) ≤ realUnit (finiteCap B) := by
  let A := (spectralPoint v).a
  let M : ℝ := N
  have large : (22:ℝ)≤M := by dsimp [M]; exact_mod_cast hm
  have pos : 0<M := by linarith only [large]
  have maxAtom i : spectralTail v i≤A := ord (by change 2+0≤2+i.val; omega)
  have sumLE := sum_le_sum (s:=univ) (fun i _ => maxAtom i)
  rw [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumLE
  change 1≤((m+2:ℕ):ℝ)*A at sumLE
  have apos : 0≤A := by
    by_contra! neg
    have bad := mul_nonpos_of_nonneg_of_nonpos (show 0≤((m+2:ℕ):ℝ) by positivity) neg.le
    linarith only [sumLE,bad]
  have newLE := sumLE.trans (mul_le_mul_of_nonneg_right (show ((m+2:ℕ):ℝ)≤M by dsimp only [M]; exact_mod_cast size) apos)
  change 1/M≤realUnit (min B.a1 (updiv S 22))
  rw [realUnit_min]
  refine le_min (((div_le_iff₀ pos).mpr (by linarith only [newLE,mul_comm A M])).trans
    (enclosed_real insideB.2.2.1).2) ?_
  have rounded := rounded_divisor_upper S (y:=22) (by decide)
  rw [realUnit_scale] at rounded
  exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) large).trans rounded

/-- The outward integer target covers the finite coefficient, including
    an absolute merit surplus of 10⁻⁶. This applies to both normalizers. -/
theorem finite_target_covers (B : Box) (z : ℤ) (Y r : ℝ) (yn : 0≤Y) (rn : 0≤r)
    (rc : r≤realUnit (finiteCap B)) (old : 7/9*Y+9/2000≤realUnit z) :
    (7/9+2*r/9)*Y+1/1000000≤realUnit (finiteTarget B z) := by
  let cap := realUnit (finiteCap B)
  have f : realUnit (7*S+2*finiteCap B)=7+2*cap := by
    rw [realUnit_add]
    simp [unit_int_multiple,cap]
  have delta : realUnit (4500000:ℤ)=9/2000 := by norm_num [realUnit,S]
  have eps : realUnit (1000:ℤ)=1/1000000 := by norm_num [realUnit,S]
  have coef : 0≤7+2*cap := by linarith only [rn,rc]
  have cub : 7/9*Y≤realUnit (z-4500000) := by rw [realUnit_sub,delta]; linarith only [old]
  have eq : (7/9+2*r/9)*Y=((7+2*r)*(7/9*Y))/7 := by ring
  have H := rounded_product_upper (7*S+2*finiteCap B) (z-4500000)
  rw [f] at H
  have step : (7+2*r)*(7/9*Y)≤realUnit (mu (7*S+2*finiteCap B) (z-4500000)) :=
    (mul_le_mul (by linarith only [rc]) cub (by positivity) coef).trans H
  have last := rounded_divisor_upper (mu (7*S+2*finiteCap B) (z-4500000)) (y:=7) (by decide)
  rw [finiteTarget,realUnit_add,eps,eq]
  exact add_le_add_left ((div_le_div_of_nonneg_right step (by norm_num)).trans last) _

/-- Any accepted finite-onset leaf strictly separates the original spectrum
    from the unrounded coefficient for its actual finite tail length. -/
theorem finite_leaf_physical_padded {m N : ℕ} (hm : 22≤N) (size : m+2≤N)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (k : Mark) (d : boxDomain B) (box : inside B (spectralPoint v))
    (ne : k≠.empty) (ok : Onset.pass B k=true) :
    7/9+2/(9*(N:ℝ)) < rho v 2 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  let r : ℝ := 1/(N:ℝ)
  let R := (p.b+dustU p.a p.j)/(p.b+u)
  let c := 7/9+2*r/9
  obtain ⟨bp,hp,h1,_,_,_,_,f⟩ := physical_spectral_point_domain v vp ord mass
  obtain ⟨u0,uu,l₁,l₂,h₃⟩ := physical_spectral_point_moments v vp ord mass
  obtain ⟨low,_,_⟩ := rounded_tail_moment_bounds B p box f d u (elementary (spectralTail v) 3) u0 l₁ l₂ h₃
  obtain ⟨ya,yr⟩ := sorted_unit_tail_mean_bounds v vp ord B d mass box
  obtain ⟨y3,R3⟩ := physical_inflated_mean_cap v vp ord mass
  have yp := universal_y_positive (by omega : 2<2+(m+2)) v vp
  have rp : 0≤r := by dsimp [r]; positivity
  have rc := finite_cap_covers_padded_tail hm size v ord mass B box
  have Rp : 0≤R := div_nonneg (by linarith only [bp,uu,u0]) (by linarith only [bp,u0])
  have ha := finite_target_covers B _ (y v 2) r yp.le rp rc ya
  have hr := finite_target_covers B _ (y v 2*R) r (mul_nonneg yp.le Rp) rp rc yr
  let T := (c+1/10000000)*y v 2
  have T0 : 0≤T := by dsimp [T,c]; positivity
  have abs : T≤realUnit (finiteTarget B (bounds B).absolute) := by
    change c*y v 2+1/1000000≤_ at ha
    dsimp only [T]
    linarith only [ha,y3]
  have rel : T*R≤realUnit (finiteTarget B (bounds B).relative) := by
    change c*(y v 2*R)+1/1000000≤_ at hr
    change y v 2*R≤3 at R3
    dsimp only [T]
    nlinarith only [hr,R3]
  obtain ⟨nf,valid⟩ := Bool.and_eq_true_iff.mp ok
  have nf' : k≠.four := by simpa using nf
  have lower := checked_pair_merit B p d box f hp h1 _ u (normalized_spectrum_lower_merits v vp ord mass)
    T T0 _ _ k ne nf' valid u0 low uu abs rel
  have ratio : c+1/10000000≤rho v 2 := (le_div_iff₀ yp).mpr lower
  have eq : 7/9+2/(9*(N:ℝ))=c := by dsimp [c,r]; ring
  rw [eq]
  linarith only [ratio]

theorem finite_cap_covers_tail {m : ℕ} (hm : 22≤m+2)
    (v : Fin (2+(m+2))→ℝ) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (insideB : inside B (spectralPoint v)) :
    1/((m+2:ℕ):ℝ) ≤ realUnit (finiteCap B) :=
  finite_cap_covers_padded_tail hm le_rfl v ord mass B insideB

theorem finite_leaf_physical {m : ℕ} (hm : 22≤m+2)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (k : Mark) (d : boxDomain B) (box : inside B (spectralPoint v))
    (ne : k≠.empty) (ok : Onset.pass B k=true) :
    7/9+2/(9*((m+2:ℕ):ℝ)) < rho v 2 :=
  finite_leaf_physical_padded hm le_rfl v vp ord mass B k d box ne ok

end
end VolumePaper.PairEnd.DirectCover
