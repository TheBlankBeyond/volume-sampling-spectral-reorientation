import VolumePaper.ExpansionFixed
import VolumePaper.ExpansionPairs
import VolumePaper.FixedBetaTwo
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.PairEnd
open VolumePaper.Model VolumePaper.Design VolumePaper.PairTail Matrix Finset Filter
open scoped BigOperators Topology

/-- Trace monotonicity on the strictly positive cone in the direction needed
to keep the two chosen inverse eigenvectors and discard the remaining mass. -/
theorem trace_inv_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (ha : A.PosDef) (hb : B.PosDef) (hgap : (A-B).PosSemidef) :
    A⁻¹.trace ≤ B⁻¹.trace := by
  have ht := ExpansionFixed.trace_inverse_tangent A B ha hb
  have hg := (hgap.mul_mul_conjTranspose_same A⁻¹).trace_nonneg
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
  rw [ha.inv.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mul,Matrix.trace_sub] at hg
  linarith

/-- Discard every inverse eigenvalue off an arbitrary chosen set of d axes
and reduce every retained eigenvalue to their common positive lower bound.
The resulting physical omission bound retains the full basis optimization. -/
theorem inverse_basis_upper {n d : ℕ} (e : Fin d ↪ Fin n) (w : Fin n → ℝ)
    (hw : ∀ i, 0<w i) {b : ℝ} (hb : 0<b) (hhead : ∀ i, b≤w (e i)) :
    x (fun i => (w i)⁻¹) (n-d) ≤ b⁻¹ * B n d := by
  classical
  let v := fun i => (w i)⁻¹
  let f (i : Fin n) := if i ∈ matchedPositions e then (1:ℝ) else 0
  have hgap (i) : 0 ≤ w i-b*f i := by
    by_cases hi : i ∈ matchedPositions e
    · obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hi
      rw [←eq]; simpa [f,matchedPositions] using sub_nonneg.mpr (hhead j)
    · simp [f,hi,(hw i).le]
  unfold x
  apply csSup_le
  · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
  rintro _ ⟨O,hO,rfl⟩
  let U := O.submatrix id e
  have hU := compressed_orthogonal_parseval e O hO
  obtain ⟨J,hJ,hdet,hbasis⟩ := exists_min_basis U (ProjectorLimit.parseval_hasBasis U hU)
  let A := principal (orientation w O) J
  let G := gram U J
  have hA : A.PosDef := (orientation_posDef w hw O hO).submatrix Subtype.val_injective
  have hG : G.PosDef := (ProjectorLimit.gram_posSemidef U J).posDef_iff_det_ne_zero.mpr hdet
  have RID : principal (orientation f O) J = G := by
    ext i j
    rw [show principal (orientation f O) J i j = orientation f O i j from rfl,
      pairtail_orient_entry]
    change _ = ∑ k : Fin d, (O i (e k))*(O j (e k))
    simp only [f,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← sum_filter]
    rw [show univ.filter (fun i => i ∈ matchedPositions e) = matchedPositions e by ext; simp,
      matchedPositions,sum_map]
  have hg := ((posSemidef_diagonal_iff.mpr hgap).mul_mul_conjTranspose_same O).submatrix
    (fun i : J => (i : Fin n))
  have eq : orientation (fun i => w i-b*f i) O = orientation w O - b • orientation f O := by
    ext i j
    simp only [pairtail_orient_entry,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  change (principal (orientation (fun i => w i-b*f i) O) J).PosSemidef at hg
  rw [eq] at hg
  have gap : (A-b • G).PosSemidef := by
    rw [← RID]
    exact hg
  have bound := trace_inv_antitone A (b • G) hA (hG.smul hb) gap
  rw [inv_smul_real G hb.ne' hdet,trace_smul,smul_eq_mul] at bound
  have hi : (orientation v O)⁻¹ = orientation w O := by
    rw [inverse_orientation O hO v (fun i => inv_ne_zero (hw i).ne')]
    simp [v]
  have hr : Model.residual (orientation v O) Jᶜ = A⁻¹.trace := by
    rw [Model.residual,compl_compl,hi]
  have hc : Jᶜ.card=n-d := by rw [card_compl,Fintype.card_fin,hJ]
  have hm : basisCost U ≤ B n d := le_csSup (ProjectorLimit.basisCost_bddAbove n d)
    ⟨U,hU,rfl⟩
  have fin : {z | ∃ I : Finset (Fin n), I.card = n-d ∧ z = Model.residual (orientation v O) I}.Finite :=
    (Set.finite_range (Model.residual (orientation v O))).subset (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
  refine (csInf_le fin.bddBelow ⟨Jᶜ,hc,rfl⟩).trans ?_
  rw [hr]
  exact bound.trans (mul_le_mul_of_nonneg_left (hbasis ▸ hm) (inv_nonneg.mpr hb.le))

/-- A finite upper bound on the physical ratio for two omissions. The
embedding may mark any pair of inverse weights at least b. -/
theorem inverse_pair_upper {k : ℕ} (hk : 0<k) (e : Fin 2 ↪ Fin (k+2))
    (w : Fin (k+2) → ℝ) (hw : ∀ i, 0<w i) (hs : ∑ i, w i=1)
    {b : ℝ} (hb : 0<b) (hh : ∀ i, b≤w (e i)) :
    rho (fun i => (w i)⁻¹) k ≤ (4/3)*(((k:ℝ)+2)/((k:ℝ)+1))*(elementary w 2/b) := by
  have h := inverse_basis_upper e w hw hb hh
  rw [show k+2-2=k by omega] at h
  have u := (design_round (n:=k+2) (d:=2) (by omega)).2
  rw [beta_two] at u
  have hp := universal_elementary_positive (show 2≤k+2 by omega) w hw
  rw [rho,ExpansionPairs.inverse_pair_mean w hw hs,div_div_eq_mul_div]
  have hu := h.trans (mul_le_mul_of_nonneg_left u (inv_nonneg.mpr hb.le))
  apply (div_le_iff₀ (by positivity)).2
  have hz : (k:ℝ)+1 ≠ 0 := by positivity
  convert mul_le_mul_of_nonneg_right hu hp.le using 1
  push_cast
  field_simp [hz,hb.ne'] <;> ring


/-- Uniform control of the order-two mean after retaining two labels. Every
remaining term has at least one tail label. -/
theorem two_weight_esp {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0<w i)
    (hs : ∑ i, w i=1) (i j : Fin n) (hij : i≠j) :
    w i*w j ≤ elementary w 2 ∧
    elementary w 2 ≤ w i*w j + (1-w i-w j) := by
  classical
  let s := (univ.erase i).erase j
  let t := ∑ q ∈ s, w q
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have E : insert j s = univ.erase i := insert_erase hj
  have F : insert i (univ.erase i) = univ := insert_erase (mem_univ _)
  have mass : t+w j+w i=1 :=
    calc
      _ = ∑ q ∈ univ.erase i, w q + w i := by rw [Finset.sum_erase_add _ _ hj]
      _ = 1 := by rw [Finset.sum_erase_add _ _ (mem_univ i),hs]
  have h1 : Diffuse.espOn w s 1=t := by simp [Diffuse.espOn,powersetCard_one,t]
  have h0 : Diffuse.espOn w s 0=1 := by simp [Diffuse.espOn]
  have hsplit (q : ℕ) := Diffuse.esp_insert w (notMem_erase i univ) q
  have hsplit' (q : ℕ) := Diffuse.esp_insert w (notMem_erase j (univ.erase i)) q
  have decomp : elementary w 2 = w i*w j+(w i+w j)*t+Diffuse.espOn w s 2 := by
    change Diffuse.espOn w univ 2 = _
    rw [←F,hsplit 1,←E,hsplit' 0,hsplit' 1,h1,h0]
    ring
  have est := Diffuse.esp_count w (fun k => (hw k).le) s 1
  rw [h1] at est
  have hnon : 0≤Diffuse.espOn w s 2 :=
    sum_nonneg (fun _ _ => prod_nonneg (fun q _ => (hw q).le))
  have ht : 0≤t := sum_nonneg (fun q _ => (hw q).le)
  norm_num at est
  change 2*Diffuse.espOn w s 2 ≤ t*t at est
  rw [decomp]
  constructor
  · linarith only [hnon,mul_nonneg (add_nonneg (hw i).le (hw j).le) ht]
  · nlinarith only [est,sq_nonneg t,mass,congrArg (fun x : ℝ => x*t) mass]

/-- On every growing sequence, convergence of any two inverse weights to
one half forces the physical ratio to lie eventually below 2/3+ε. -/
theorem inverse_equal_atoms_upper {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (w : ∀ j, Fin (k j+2) → ℝ) (hw : ∀ j i, 0<w j i) (hs : ∀ j, ∑ i, w j i=1)
    (e : ∀ j, Fin 2 ↪ Fin (k j+2))
    (h₀ : Tendsto (fun j => w j (e j 0)) atTop (𝓝 (1/2)))
    (h₁ : Tendsto (fun j => w j (e j 1)) atTop (𝓝 (1/2))) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, rho (fun i => (w j i)⁻¹) (k j) < 2/3+ε := by
  let a := fun j => w j (e j 0)
  let c := fun j => w j (e j 1)
  let b := fun j => min (a j) (c j)
  change Tendsto a _ _ at h₀
  change Tendsto c _ _ at h₁
  have hlim : Tendsto (fun j => elementary (w j) 2) atTop (𝓝 (1/4:ℝ)) := by
    have hpair (j) := two_weight_esp (w j) (hw j) (hs j) (e j 0) (e j 1)
      ((e j).injective.ne (by decide))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
      (fun j => (hpair j).1) (fun j => (hpair j).2)
    · convert h₀.mul h₁ using 1 <;> norm_num
    · convert (h₀.mul h₁).add (((tendsto_const_nhds (x:=(1:ℝ))).sub h₀).sub h₁) using 1 <;> norm_num
  have hb : Tendsto b atTop (𝓝 (1/2:ℝ)) := by simpa [b] using h₀.min h₁
  have H : Tendsto (fun j => (k j:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have hratio : Tendsto (fun j => ((k j:ℝ)+2)/((k j:ℝ)+1)) atTop (𝓝 (1:ℝ)) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop H
    have hr := (tendsto_const_nhds (x:=(1:ℝ))).add hh
    rw [add_zero] at hr
    exact hr.congr (fun j => by field_simp [show (k j:ℝ)+1≠0 by positivity]; ring)
  have hfinal : Tendsto (fun j => (4/3)*(((k j:ℝ)+2)/((k j:ℝ)+1))*(elementary (w j) 2/b j))
      atTop (𝓝 (2/3:ℝ)) := by
    convert (hratio.const_mul (4/3)).mul (hlim.div hb (by norm_num)) using 1 <;> norm_num
  intro ε he
  filter_upwards [(tendsto_order.1 hfinal).2 (2/3+ε) (by linarith),
    hk.eventually (eventually_ge_atTop 1)] with j hj hkj
  exact (inverse_pair_upper (by omega) (e j) (w j) (hw j) (hs j)
    (lt_min (hw j _) (hw j _)) (by
      intro i; fin_cases i
      · exact min_le_left .. 
      · exact min_le_right ..)).trans_lt hj



/-- Squared masses determine the second elementary symmetric function. -/
theorem esp_two_moment {n : ℕ} (w : Fin n → ℝ) (s : Finset (Fin n)) :
    2*Diffuse.espOn w s 2 = (∑ i ∈ s, w i)^2 - ∑ i ∈ s, (w i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Diffuse.espOn,powersetCard_eq_empty.mpr (show (∅ : Finset (Fin n)).card<2 by simp)]
  | insert i s hi ih =>
    rw [Diffuse.esp_insert w hi 1,show Diffuse.espOn w s 1 = ∑ i ∈ s, w i by
      simp [Diffuse.espOn,powersetCard_one],sum_insert hi,sum_insert hi]
    linarith only [ih,show (w i + ∑ j ∈ s, w j)^2 =
      (w i)^2+2*w i*(∑ j ∈ s, w j)+(∑ j ∈ s, w j)^2 by ring]

/-- For every positive inverse spectrum, elementary physical orientations
exclude limiting largest weights outside the central third. -/
theorem inverse_largest_weight_lower {k : ℕ} (w : Fin (k+2) → ℝ)
    (hw : ∀ i, 0<w i) (hs : ∑ i, w i=1) (order : Monotone w) :
    let a := w (Fin.last (k+1))
    max (1-a) a ≤ rho (fun i => (w i)⁻¹) k := by
  classical
  let i := Fin.last (k+1)
  let a := w i
  let e := elementary w 2
  have hbound := ExpansionPairs.inverse_pair_elementary_orientations w hw order hs
  have he := universal_elementary_positive (show 2 ≤ k+2 by omega) w hw
  have ht : 0<(k:ℝ)+1 := by positivity
  have ha : 0<a := hw _
  have sumsq := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_right (order (Fin.le_last j)) (hw j).le
  change (∑ j, w j*w j) ≤ ∑ j, a * w j at sumsq
  rw [←mul_sum,hs,mul_one] at sumsq
  have hm := esp_two_moment w univ
  change 2*e = (∑ j, w j)^2-∑ j, (w j)^2 at hm
  rw [hs,one_pow] at hm
  simp only [←pow_two] at sumsq
  let s := univ.erase i
  have sum_s : (∑ j ∈ s, w j)+a=1 := (sum_erase_add _ _ (mem_univ i)).trans hs
  have h1 : Diffuse.espOn w s 1=1-a := by
    rw [show Diffuse.espOn w s 1 = ∑ j ∈ s, w j by simp [Diffuse.espOn,powersetCard_one]]
    linarith
  have he' := Diffuse.esp_insert w (notMem_erase i univ) 1
  rw [insert_erase (mem_univ i),show Diffuse.espOn w (univ.erase i) 1=1-a from h1] at he'
  have hrest : 0 ≤ Diffuse.espOn w s 2 := sum_nonneg (fun _ _ => prod_nonneg (fun j _ => (hw j).le))
  have he₀ : a*(1-a) ≤ e := by
    change e=Diffuse.espOn w s 2+a*(1-a) at he'
    linarith
  have hrem : 0<1-a := by
    have mass := hs
    rw [Fin.sum_univ_castSucc] at mass
    have hp := sum_pos (s:=(univ : Finset (Fin (k+1)))) (fun j _ => hw j.castSucc) univ_nonempty
    change (∑ j : Fin (k+1), w j.castSucc)+a=1 at mass
    linarith
  change max (1-a) a ≤ _
  apply le_trans _ hbound
  change max (1-a) a ≤ max (2*((k:ℝ)+2)) (((k:ℝ)+1)/(1-a)+a⁻¹) * (e/((k:ℝ)+1))
  have fac : 0≤e/((k:ℝ)+1) := div_nonneg he.le ht.le
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) fac)
    have cnt : 1 ≤ ((k:ℝ)+2)/((k:ℝ)+1) := (one_le_div ht).mpr (by linarith)
    calc
      _ ≤ 2*e := by linarith
      _ ≤ (((k:ℝ)+2)/((k:ℝ)+1))*(2*e) := le_mul_of_one_le_left (by positivity) cnt
      _ = _ := by ring
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) fac)
    calc
      a ≤ e/(1-a) := (le_div_iff₀ hrem).2 he₀
      _ = (((k:ℝ)+1)/(1-a))*(e/((k:ℝ)+1)) := by field_simp [ht.ne',hrem.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr ha.le)) fac

theorem inverse_largest_weight_window {k : ℕ → ℕ} (w : ∀ j, Fin (k j+2) → ℝ)
    (hw : ∀ j i, 0<w j i) (hs : ∀ j, ∑ i, w j i=1) (order : ∀ j, Monotone (w j))
    {a : ℝ} (ha : Tendsto (fun j => w j (Fin.last (k j+1))) atTop (𝓝 a))
    (hr : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3))) :
    1/3 ≤ a ∧ a ≤ 2/3 := by
  have left (j) := (le_max_left ..).trans (inverse_largest_weight_lower (w j) (hw j) (hs j) (order j))
  have right (j) := (le_max_right ..).trans (inverse_largest_weight_lower (w j) (hw j) (hs j) (order j))
  have h := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=(1:ℝ))).sub ha) hr left
  exact ⟨by linarith,le_of_tendsto_of_tendsto' ha hr right⟩

end VolumePaper.PairEnd

