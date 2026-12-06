import VolumePaper.PairEndSortedLimit
import VolumePaper.PairEndCrossClosed

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- A strict four-way block witness excludes every low physical-game
limit for arbitrary positive ordered spectra. The reserve and diffuse
subsequences may have unrelated internal scales. -/
theorem positive_tail_blocks_exclude {k R D : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hn : ∀j,3+R j+D j=k j+2) (hD : ∀j,0<D j) (hDg : Tendsto D atTop atTop)
    (hshare : Tendsto (fun j => (D j:ℝ)/(k j+2:ℕ)) atTop (𝓝 1))
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ho : ∀j,Antitone (w j))
    (A : Fin 3 → ℝ) {L e W r d : ℝ} (he : 0<e) (hL : L≤2/3) (hW : 0≤W) (hr : 0≤r)
    (ht : 0<W+r) (hN : (∑i,A i)+W+r=1) (ha : 1/3≤A 0) (hb : ∀i,0≤A i ∧ A i≤A 0)
    (hd : 0<d) (hm : Cover.BlockMerits (A 0) (W+r) (∑i,A i) W r (elementary A 2) e d)
    (hal : ∀i,Tendsto (fun j => leadingThree (w j) (by have := hn j; omega) i) atTop (𝓝 (A i)))
    (hδ : Tendsto (fun j => diffuseSlice (w j) (R j) (D j) (hn j) ⟨0,hD j⟩) atTop (𝓝 0))
    (hrl : Tendsto (fun j => ∑i,diffuseSlice (w j) (R j) (D j) (hn j) i) atTop (𝓝 r))
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L))
    (hem : Tendsto (fun j => elementary (w j) 2) atTop (𝓝 e)) : False := by
  let s := ∑i,A i
  have hA : 0<A 0 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/3) ha
  obtain ⟨p,q,hp,hq,hpq,hM⟩ := Cover.block_witness_strict hA ht hd hW hr he hm
  let u := p*r/3
  have hu : 0≤u := by dsimp [u]; positivity
  have hp' : p<1 := by linarith only [hpq,hq]
  have hs' : 0≤s := sum_nonneg (fun i _ => (hb i).1)
  have hr' : r≤1 := by dsimp only [s] at hs'; linarith only [hs',hW,hN]
  have hlow : u≤A 0 := by
    have := mul_le_mul hp'.le hr' hr zero_le_one
    dsimp only [u]; linarith only [this,ha]
  have hE : 0≤elementary A 2 := by
    unfold elementary
    exact sum_nonneg (fun J _ => prod_nonneg (fun i _ => (hb i).1))
  have den : 0≤elementary A 2+2*u*s+3*u^2 := by positivity
  obtain ⟨Q,hQ,hX⟩ := three_axis_cross_closed A (fun i => (hb i).1) hu
  let C := orientation A Q
  have hsym : C.IsHermitian := ((posSemidef_diagonal_iff.mpr
    (fun i => (hb i).1)).mul_mul_conjTranspose_same Q).isHermitian
  have cross (i j : Fin 3) (hij : i≠j) : 2*(s+3*u)*((C i i+u)*(C j j+u)-(C i j)^2)≤
      (elementary A 2+2*u*s+3*u^2)*((C i i+u)+(C j j+u)) := by
    have HH := hX i j hij
    have sym : C j i=C i j := by simpa using hsym.apply i j
    change 2*(s+3*u)*((u • (1 : Square 3)+C) i i*(u • (1 : Square 3)+C) j j-
      (u • (1 : Square 3)+C) i j*(u • (1 : Square 3)+C) j i)≤
      (elementary A 2+2*u*s+3*u^2)*((u • (1 : Square 3)+C) i i+(u • (1 : Square 3)+C) j j) at HH
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,if_true,if_neg hij,if_neg hij.symm,
      smul_eq_mul,mul_one,mul_zero,zero_add,sym] at HH
    linarith only [HH]
  obtain ⟨l,z,bad⟩ := sorted_limit_obstruction hk hn hD hDg hshare w hw hs ho A he hp hp' hal hδ hrl hρ hem Q hQ
  have cap : L/(e*(p/3))≤2/(e*p) := by field_simp; linarith only [hL]
  have eq : 1-s-p*r=W+q*r := by dsimp only [s]; nlinarith only [hN,congrArg (· * r) hpq]
  have eq' : 1-p=q := by linarith only [hpq]
  change BadPair _ (regionDiag C (fun _ => u) (p/3*((1-s-p*r)/(1-p))) l)
    (regionDiag C (fun _ => u) (p/3*((1-s-p*r)/(1-p))) z) _ at bad
  rw [eq,eq'] at bad
  exact strict_patterns_impossible C hM hu hlow den (orientation_window A hb Q hQ) cross l z (bad.mono cap)

end VolumePaper.PairEnd
