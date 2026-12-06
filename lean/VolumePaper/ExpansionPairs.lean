import VolumePaper.PairTailTheorem
import VolumePaper.UniversalESP
import VolumePaper.DiffuseAverage
import VolumePaper.UniversalHarmonic

namespace VolumePaper.ExpansionPairs
open Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.Diffuse
open scoped BigOperators Topology

/-- The elementary-symmetric mean with two distinguished heads. The tail sum
and both head coordinates are taken from the actual ordered spectrum. -/
theorem pair_mean_lower {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) (hs : Antitone v) :
    3 * S₂ v ≤ y v 2 *
      (1 + 2 * (S₂ v / v ⟨1,by omega⟩) + (S₂ v / v ⟨1,by omega⟩)^2/2) := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let a := v i
  let b := v j
  let s := (univ.erase i).erase j
  let S := S₂ v
  let f := 1 + 2*(S/b) + (S/b)^2/2
  have hi : i ≠ j := by simp [i,j]
  have hi' : i ∉ univ.erase i := notMem_erase i _
  have hj' : j ∉ s := notMem_erase j _
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hi.symm,mem_univ _⟩
  have eqj : insert j s = univ.erase i := insert_erase hj
  have eqi : insert i (univ.erase i) = univ := insert_erase (mem_univ _)
  have hsum : (∑ k ∈ s, v k) = S := by
    have eqs : s = univ.filter (fun t : Fin n => 2 ≤ t.val) := by
      ext t
      simp only [s,mem_erase,mem_univ,true_and,and_true,mem_filter,ne_eq,Fin.ext_iff,i,j]
      omega
    rw [eqs,sum_filter]
    rfl
  have h1 : espOn v s 1 = S := by simpa [espOn,powersetCard_one] using hsum
  have h0 : espOn v s 0 = 1 := by simp [espOn]
  have SPL (k : ℕ) : elementary v (k+1) =
      espOn v (univ.erase i) (k+1)+a*espOn v (univ.erase i) k := by
    have h := esp_insert v hi' k
    rw [eqi] at h
    exact h
  have SPL' (k : ℕ) : espOn v (univ.erase i) (k+1) =
      espOn v s (k+1) + b*espOn v s k := by
    simpa only [eqj] using esp_insert v hj' k
  have E2 : elementary v 2 = a*b+(a+b)*S+espOn v s 2 := by
    rw [SPL 1,SPL' 1,SPL' 0,h1,h0]
    ring
  have E3 : elementary v 3 = a*b*S+(a+b)*espOn v s 2+espOn v s 3 := by
    rw [SPL 2,SPL' 2,SPL' 1,h1]
    ring
  have ha : 0<a := hv i
  have hb : 0<b := hv j
  have hab : b≤a := hs (show i≤j by change (0:ℕ)≤1; omega)
  have hS : 0≤S := hsum ▸ sum_nonneg (fun k _ => (hv k).le)
  have hf : 0≤f := by dsimp [f]; positivity
  have hU := esp_count v (fun k => (hv k).le) s 1
  rw [hsum,h1] at hU
  have hU' : espOn v s 2 ≤ S^2/2 := by norm_num at hU; nlinarith only [hU]
  have hnon (k : ℕ) : 0 ≤ espOn v s k := sum_nonneg (fun _ _ => prod_nonneg (fun t _ => (hv t).le))
  have hden : elementary v 2 ≤ a*b*f := calc
    _ ≤ a*b+(a+a)*S+S^2/2 := by
      rw [E2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hS,hU']
    _ ≤ a*b*f := by
      dsimp only [f]
      field_simp [hb.ne']
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg S)]
  have hnum : a*b*S ≤ elementary v 3 := by
    rw [E3]
    linarith only [mul_nonneg (add_nonneg ha.le hb.le) (hnon 2),hnon 3]
  have cmp : S*elementary v 2 ≤ f*elementary v 3 := calc
    _ ≤ S*(a*b*f) := mul_le_mul_of_nonneg_left hden hS
    _ = f*(a*b*S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum hf
  have pos := universal_elementary_positive (show 2 ≤ n by omega) v hv
  change 3*S ≤ ((2:ℝ)+1)*elementary v 3/elementary v 2*f
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  nlinarith only [cmp]

/-- A finite upper bound on the physical pair maximin divided by its true
volume mean, with no relation required between the two leading eigenvalues. -/
theorem direct_pair_ratio_upper {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ)
    (hv : ∀ i, 0<v i) (hs : Antitone v) :
    rho v 2 ≤ ((7+2*(v ⟨2,by omega⟩/S₂ v))/9) *
      (1+2*(S₂ v/v ⟨1,by omega⟩)+(S₂ v/v ⟨1,by omega⟩)^2/2) := by
  let A := v ⟨2,by omega⟩
  let S := S₂ v
  let f := 1+2*(S/v ⟨1,by omega⟩)+(S/v ⟨1,by omega⟩)^2/2
  have hS : 0<S := by
    unfold S S₂
    apply sum_pos'
    · intro i _
      simp only [tailEv]
      split
      · exact (hv i).le
      · exact le_rfl
    · exact ⟨⟨2,by omega⟩,mem_univ _,by simpa [tailEv] using hv ⟨2,by omega⟩⟩
  have hA : 0<A := hv _
  have hy := universal_y_positive (show 2<n by omega) v hv
  have hx : x v 2 ≤ (7*S+2*A)/3 := pairtail_x hn v hv hs
  have hm : 3*S ≤ y v 2*f := pair_mean_lower hn v hv hs
  change x v 2 / y v 2 ≤ ((7+2*(A/S))/9)*f
  rw [div_le_iff₀ hy]
  apply hx.trans
  calc (7*S+2*A)/3 = ((7+2*(A/S))/9)*(3*S) := by field_simp; ring
       _ ≤ ((7+2*(A/S))/9)*(y v 2*f) := mul_le_mul_of_nonneg_left hm (by positivity)
       _ = _ := by ring

private theorem null_face_box (a u e x X w W : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (ha : x ≤ a) (hA : a ≤ X) (hu : w ≤ u) (hU : u ≤ W)
    (hs : a + 3*u ≤ 1) (he : 0 ≤ e)
    (hl : 1-a*(1-3*u) ≤ 2*e) (hl' : 1-a^2-(1-a-3*u)^2 ≤ 2*e)
    (test : let d := max (1-X*(1-3*w)) (1-X^2-(1-x-3*w)^2) / 2
            x+3*w > 1 ∨ 2*d > 2/3 ∨ 3*d > 2*(1-x) ∨ d*(x+w)>4*X*W) :
    2*e>2/3 ∨ 3*e>2*(1-a) ∨ e*(a+u)>4*a*u := by
  let d := max (1-X*(1-3*w)) (1-X^2-(1-x-3*w)^2) / 2
  have ha0 := hx.trans ha
  have hu0 := hw.trans hu
  have hX0 := ha0.trans hA
  have hW0 := hu0.trans hU
  have gp : a*(1-3*u) ≤ X*(1-3*w) :=
    mul_le_mul hA (by linarith) (by linarith) hX0
  have aq := mul_self_le_mul_self ha0 hA
  have zq := mul_self_le_mul_self (show 0≤1-a-3*u by linarith)
    (show 1-a-3*u≤1-x-3*w by linarith)
  have hd : d ≤ e := by
    dsimp only [d]
    rw [div_le_iff₀ (by norm_num),max_le_iff]
    constructor
    · linarith
    · nlinarith only [aq,zq,hl']
  change x+3*w > 1 ∨ 2*d>2/3 ∨ 3*d>2*(1-x) ∨ d*(x+w)>4*X*W at test
  rcases test with h|h|h|h
  · linarith
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · right; right
    have t1 := mul_le_mul_of_nonneg_right hd (add_nonneg hx hw)
    have t2 := mul_le_mul_of_nonneg_left (add_le_add ha hu) he
    have t3 := mul_le_mul hA hU hu0 hX0
    linarith

/-- Strict protection on the zero-reserve face of the inverse three-atom
game. This finite proof uses exact real inequalities on all 45 rectangles. -/
theorem inverse_three_atom_cover (a b c u : ℝ)
    (amin : 1/3 ≤ a) (amax : a ≤ 2/3) (umin : 0 ≤ u) (umax : u ≤ 2/9)
    (hab : b ≤ a) (hbc : c ≤ b) (hc : 0≤c) (mass : a+b+c+3*u=1) :
    let e := (1-a^2-b^2-c^2)/2
    2*e>2/3 ∨ 3*e>2*(1-a) ∨ e*(a+u)>4*a*u := by
  let e := (1-a^2-b^2-c^2)/2
  change 2*e>2/3 ∨ 3*e>2*(1-a) ∨ e*(a+u)>4*a*u
  have hb := hc.trans hbc
  have ha := hb.trans hab
  have hs : a+3*u ≤ 1 := by linarith
  have hl : 1-a*(1-3*u) ≤ 2*e := by
    dsimp only [e]
    nlinarith only [congrArg (fun x : ℝ => a*x) mass,
      mul_nonneg hb (sub_nonneg.mpr hab),mul_nonneg hc (sub_nonneg.mpr (hbc.trans hab))]
  have hl' : 1-a^2-(1-a-3*u)^2 ≤ 2*e := by
    rw [show 1-a-3*u=b+c by linarith]
    dsimp only [e]; nlinarith only [mul_nonneg hb hc]
  have he : 0 ≤ e := by
    nlinarith only [hl,amax,mul_nonneg ha umin]
  have box (x X w W : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w)
      (h0 : x ≤ a) (h1 : a ≤ X) (h2 : w ≤ u) (h3 : u ≤ W) :=
    null_face_box a u e x X w W hx hw h0 h1 h2 h3 hs he hl hl'
  rcases le_total a ((1/2) : ℝ) with cut0|cut0
  · rcases le_total u ((1/9) : ℝ) with cut1|cut1
    · rcases le_total a ((5/12) : ℝ) with cut2|cut2
      · rcases le_total u ((1/18) : ℝ) with cut3|cut3
        · exact box (1/3) (5/12) 0 (1/18) (by norm_num) (by norm_num) amin cut2 umin cut3 (by norm_num [max_def])
        · rcases le_total a ((3/8) : ℝ) with cut4|cut4
          · exact box (1/3) (3/8) (1/18) (1/9) (by norm_num) (by norm_num) amin cut4 cut3 cut1 (by norm_num [max_def])
          · rcases le_total u ((1/12) : ℝ) with cut5|cut5
            · exact box (3/8) (5/12) (1/18) (1/12) (by norm_num) (by norm_num) cut4 cut2 cut3 cut5 (by norm_num [max_def])
            · exact box (3/8) (5/12) (1/12) (1/9) (by norm_num) (by norm_num) cut4 cut2 cut5 cut1 (by norm_num [max_def])
      · rcases le_total u ((1/18) : ℝ) with cut3|cut3
        · rcases le_total a ((11/24) : ℝ) with cut4|cut4
          · exact box (5/12) (11/24) 0 (1/18) (by norm_num) (by norm_num) cut2 cut4 umin cut3 (by norm_num [max_def])
          · exact box (11/24) (1/2) 0 (1/18) (by norm_num) (by norm_num) cut4 cut0 umin cut3 (by norm_num [max_def])
        · rcases le_total a ((11/24) : ℝ) with cut4|cut4
          · rcases le_total u ((1/12) : ℝ) with cut5|cut5
            · rcases le_total a ((7/16) : ℝ) with cut6|cut6
              · exact box (5/12) (7/16) (1/18) (1/12) (by norm_num) (by norm_num) cut2 cut6 cut3 cut5 (by norm_num [max_def])
              · exact box (7/16) (11/24) (1/18) (1/12) (by norm_num) (by norm_num) cut6 cut4 cut3 cut5 (by norm_num [max_def])
            · exact box (5/12) (11/24) (1/12) (1/9) (by norm_num) (by norm_num) cut2 cut4 cut5 cut1 (by norm_num [max_def])
          · rcases le_total u ((1/12) : ℝ) with cut5|cut5
            · rcases le_total a ((23/48) : ℝ) with cut6|cut6
              · exact box (11/24) (23/48) (1/18) (1/12) (by norm_num) (by norm_num) cut4 cut6 cut3 cut5 (by norm_num [max_def])
              · exact box (23/48) (1/2) (1/18) (1/12) (by norm_num) (by norm_num) cut6 cut0 cut3 cut5 (by norm_num [max_def])
            · rcases le_total a ((23/48) : ℝ) with cut6|cut6
              · exact box (11/24) (23/48) (1/12) (1/9) (by norm_num) (by norm_num) cut4 cut6 cut5 cut1 (by norm_num [max_def])
              · exact box (23/48) (1/2) (1/12) (1/9) (by norm_num) (by norm_num) cut6 cut0 cut5 cut1 (by norm_num [max_def])
    · rcases le_total a ((5/12) : ℝ) with cut2|cut2
      · exact box (1/3) (5/12) (1/9) (2/9) (by norm_num) (by norm_num) amin cut2 cut1 umax (by norm_num [max_def])
      · exact box (5/12) (1/2) (1/9) (2/9) (by norm_num) (by norm_num) cut2 cut0 cut1 umax (by norm_num [max_def])
  · rcases le_total u ((1/9) : ℝ) with cut1|cut1
    · rcases le_total a ((7/12) : ℝ) with cut2|cut2
      · rcases le_total u ((1/18) : ℝ) with cut3|cut3
        · rcases le_total a ((13/24) : ℝ) with cut4|cut4
          · rcases le_total u ((1/36) : ℝ) with cut5|cut5
            · exact box (1/2) (13/24) 0 (1/36) (by norm_num) (by norm_num) cut0 cut4 umin cut5 (by norm_num [max_def])
            · exact box (1/2) (13/24) (1/36) (1/18) (by norm_num) (by norm_num) cut0 cut4 cut5 cut3 (by norm_num [max_def])
          · rcases le_total u ((1/36) : ℝ) with cut5|cut5
            · exact box (13/24) (7/12) 0 (1/36) (by norm_num) (by norm_num) cut4 cut2 umin cut5 (by norm_num [max_def])
            · exact box (13/24) (7/12) (1/36) (1/18) (by norm_num) (by norm_num) cut4 cut2 cut5 cut3 (by norm_num [max_def])
        · rcases le_total a ((13/24) : ℝ) with cut4|cut4
          · rcases le_total u ((1/12) : ℝ) with cut5|cut5
            · rcases le_total a ((25/48) : ℝ) with cut6|cut6
              · rcases le_total u ((5/72) : ℝ) with cut7|cut7
                · exact box (1/2) (25/48) (1/18) (5/72) (by norm_num) (by norm_num) cut0 cut6 cut3 cut7 (by norm_num [max_def])
                · exact box (1/2) (25/48) (5/72) (1/12) (by norm_num) (by norm_num) cut0 cut6 cut7 cut5 (by norm_num [max_def])
              · rcases le_total u ((5/72) : ℝ) with cut7|cut7
                · exact box (25/48) (13/24) (1/18) (5/72) (by norm_num) (by norm_num) cut6 cut4 cut3 cut7 (by norm_num [max_def])
                · exact box (25/48) (13/24) (5/72) (1/12) (by norm_num) (by norm_num) cut6 cut4 cut7 cut5 (by norm_num [max_def])
            · rcases le_total a ((25/48) : ℝ) with cut6|cut6
              · rcases le_total u ((7/72) : ℝ) with cut7|cut7
                · rcases le_total a ((49/96) : ℝ) with cut8|cut8
                  · exact box (1/2) (49/96) (1/12) (7/72) (by norm_num) (by norm_num) cut0 cut8 cut5 cut7 (by norm_num [max_def])
                  · exact box (49/96) (25/48) (1/12) (7/72) (by norm_num) (by norm_num) cut8 cut6 cut5 cut7 (by norm_num [max_def])
                · exact box (1/2) (25/48) (7/72) (1/9) (by norm_num) (by norm_num) cut0 cut6 cut7 cut1 (by norm_num [max_def])
              · exact box (25/48) (13/24) (1/12) (1/9) (by norm_num) (by norm_num) cut6 cut4 cut5 cut1 (by norm_num [max_def])
          · rcases le_total u ((1/12) : ℝ) with cut5|cut5
            · rcases le_total a ((9/16) : ℝ) with cut6|cut6
              · rcases le_total u ((5/72) : ℝ) with cut7|cut7
                · exact box (13/24) (9/16) (1/18) (5/72) (by norm_num) (by norm_num) cut4 cut6 cut3 cut7 (by norm_num [max_def])
                · exact box (13/24) (9/16) (5/72) (1/12) (by norm_num) (by norm_num) cut4 cut6 cut7 cut5 (by norm_num [max_def])
              · exact box (9/16) (7/12) (1/18) (1/12) (by norm_num) (by norm_num) cut6 cut2 cut3 cut5 (by norm_num [max_def])
            · exact box (13/24) (7/12) (1/12) (1/9) (by norm_num) (by norm_num) cut4 cut2 cut5 cut1 (by norm_num [max_def])
      · rcases le_total u ((1/18) : ℝ) with cut3|cut3
        · rcases le_total a ((5/8) : ℝ) with cut4|cut4
          · rcases le_total u ((1/36) : ℝ) with cut5|cut5
            · exact box (7/12) (5/8) 0 (1/36) (by norm_num) (by norm_num) cut2 cut4 umin cut5 (by norm_num [max_def])
            · exact box (7/12) (5/8) (1/36) (1/18) (by norm_num) (by norm_num) cut2 cut4 cut5 cut3 (by norm_num [max_def])
          · rcases le_total u ((1/36) : ℝ) with cut5|cut5
            · exact box (5/8) (2/3) 0 (1/36) (by norm_num) (by norm_num) cut4 amax umin cut5 (by norm_num [max_def])
            · exact box (5/8) (2/3) (1/36) (1/18) (by norm_num) (by norm_num) cut4 amax cut5 cut3 (by norm_num [max_def])
        · rcases le_total a ((5/8) : ℝ) with cut4|cut4
          · rcases le_total u ((1/12) : ℝ) with cut5|cut5
            · rcases le_total a ((29/48) : ℝ) with cut6|cut6
              · exact box (7/12) (29/48) (1/18) (1/12) (by norm_num) (by norm_num) cut2 cut6 cut3 cut5 (by norm_num [max_def])
              · exact box (29/48) (5/8) (1/18) (1/12) (by norm_num) (by norm_num) cut6 cut4 cut3 cut5 (by norm_num [max_def])
            · exact box (7/12) (5/8) (1/12) (1/9) (by norm_num) (by norm_num) cut2 cut4 cut5 cut1 (by norm_num [max_def])
          · exact box (5/8) (2/3) (1/18) (1/9) (by norm_num) (by norm_num) cut4 amax cut3 cut1 (by norm_num [max_def])
    · rcases le_total a ((7/12) : ℝ) with cut2|cut2
      · rcases le_total u ((1/6) : ℝ) with cut3|cut3
        · rcases le_total a ((13/24) : ℝ) with cut4|cut4
          · exact box (1/2) (13/24) (1/9) (1/6) (by norm_num) (by norm_num) cut0 cut4 cut1 cut3 (by norm_num [max_def])
          · exact box (13/24) (7/12) (1/9) (1/6) (by norm_num) (by norm_num) cut4 cut2 cut1 cut3 (by norm_num [max_def])
        · exact box (1/2) (7/12) (1/6) (2/9) (by norm_num) (by norm_num) cut0 cut2 cut3 umax (by norm_num [max_def])
      · rcases le_total u ((1/6) : ℝ) with cut3|cut3
        · rcases le_total a ((5/8) : ℝ) with cut4|cut4
          · exact box (7/12) (5/8) (1/9) (1/6) (by norm_num) (by norm_num) cut2 cut4 cut1 cut3 (by norm_num [max_def])
          · exact box (5/8) (2/3) (1/9) (1/6) (by norm_num) (by norm_num) cut4 amax cut1 cut3 (by norm_num [max_def])
        · exact box (7/12) (2/3) (1/6) (2/9) (by norm_num) (by norm_num) cut2 amax cut3 umax (by norm_num [max_def])

#print axioms inverse_three_atom_cover

/-- The finite inverse-pair volume mean on a normalized inverse spectrum. -/
theorem inverse_pair_mean {k : ℕ} (w : Fin (k+2) → ℝ) (hw : ∀ i, 0<w i)
    (total : ∑ i, w i = 1) :
    y (fun i => (w i)⁻¹) k = ((k:ℝ)+1)/elementary w 2 := by
  have hp := prod_ne_zero_iff.mpr (fun i (_ : i∈univ) => (hw i).ne')
  have h2 := universal_elementary_positive (show 2 ≤ k+2 by omega) w hw
  rw [y,elementary_reciprocal (by omega) w (fun i => (hw i).ne'),
    elementary_reciprocal (by omega) w (fun i => (hw i).ne'),
    show k+2-(k+1)=1 by omega,show k+2-k=2 by omega,universal_elementary_one,total]
  field_simp

/-- The diagonal-equalizing and largest-inverse-weight-isolating orientations
give finite physical guarantees on every ordered positive inverse spectrum. -/
theorem inverse_pair_elementary_orientations {k : ℕ} (w : Fin (k+2) → ℝ)
    (hw : ∀ i, 0<w i) (order : Monotone w) (total : ∑ i, w i=1) :
    let a := w (Fin.last (k+1))
    max (2*((k:ℝ)+2)) (((k:ℝ)+1)/(1-a)+a⁻¹) *
       (elementary w 2 / ((k:ℝ)+1)) ≤ rho (fun i => (w i)⁻¹) k := by
  classical
  let v := fun i => (w i)⁻¹
  let a := w (Fin.last (k+1))
  have hv (i) : 0<v i := inv_pos.mpr (hw i)
  have hmon : Antitone v := fun _ j hj => inv_anti₀ (hw _) (order hj)
  have hpos : 0 < (k:ℝ)+2 := by positivity
  have hks : 0 < (k:ℝ)+1 := by positivity
  have hnorm : ∑ i,w i = (k+2:ℕ)*(1/((k:ℝ)+2)) := by
    rw [total]; push_cast; field_simp
  obtain ⟨O,hO,hdiag⟩ := orientation_constant_diagonal w _ hnorm
  have diag : 2*((k:ℝ)+2) ≤ x v k := by
    apply x_lower_of_orientation (by omega) v hv O hO
    intro I hI
    apply le_trans _ (reciprocal_diagonal_sum_le_residual _ (orientation_posDef v hv O hO) I)
    have hh (i) : (orientation v O)⁻¹ i i = 1/((k:ℝ)+2) := by
      rw [inverse_orientation O hO v (fun j => (hv j).ne')]
      simpa [v] using hdiag i
    have hc : Iᶜ.card=2 := by rw [card_compl,Fintype.card_fin,hI]; omega
    simp [hh,hc]
    linarith
  have pref := universal_harmonic_prefix k 1 v hv hmon
  have hs : (∑ i : Fin (k+1), w (i.castAdd 1)) = 1-a := by
    have t := total
    rw [Fin.sum_univ_castSucc] at t
    change (∑ i : Fin (k+1), w i.castSucc) = 1-w (Fin.last (k+1))
    linarith
  have iso : ((k:ℝ)+1)/(1-a)+a⁻¹ ≤ x v k := by
    simpa [v,hs,a,Fin.sum_univ_one] using pref
  have H := max_le diag iso
  have ym := inverse_pair_mean w hw total
  have h2 := universal_elementary_positive (show 2 ≤ k+2 by omega) w hw
  change _ ≤ x v k / y v k
  rw [show y v k=((k:ℝ)+1)/elementary w 2 from ym,div_div_eq_mul_div]
  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right H (div_nonneg h2.le hks.le)

#print axioms inverse_pair_mean
#print axioms inverse_pair_elementary_orientations

#print axioms pair_mean_lower
#print axioms direct_pair_ratio_upper
end VolumePaper.ExpansionPairs
