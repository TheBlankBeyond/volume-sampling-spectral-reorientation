import VolumePaper.PairEndConcentrated

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- Concentrating a normalized positive spectrum on finitely many specified
labels determines the exact limiting unordered-pair normalization. -/
theorem concentrated_pair_mass {d : ℕ} (n : ℕ → ℕ) (hd : ∀j,d≤n j)
    (w : ∀j,Fin (n j) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1)
    (a : Fin d → ℝ) (has : ∑i,a i=1)
    (hl : ∀i,Tendsto (fun j => w j (Fin.castLE (hd j) i)) atTop (𝓝 (a i))) :
    Tendsto (fun j => elementary (w j) 2) atTop (𝓝 ((1-∑i,(a i)^2)/2)) := by
  let H (j : ℕ) (i : Fin d) := w j (Fin.castLE (hd j) i)
  have mass := tendsto_finsetSum (univ : Finset (Fin d)) (fun i _ => hl i)
  change Tendsto (fun j => ∑i,H j i) atTop (𝓝 (∑i,a i)) at mass
  rw [has] at mass
  have head := tendsto_finsetSum (univ : Finset (Fin d)) (fun i _ => (hl i).pow 2)
  change Tendsto (fun j => ∑i,(H j i)^2) atTop (𝓝 (∑i,(a i)^2)) at head
  have bounds (j) : (∑i,(H j i)^2)≤∑i,(w j i)^2 ∧
      (∑i,(w j i)^2)≤(∑i,(H j i)^2)+(1-∑i,H j i) := by
    let e := Fin.castLEEmb (hd j)
    let S := univ.map e
    have split (f : ℝ → ℝ) : (∑i,f (w j i))=(∑i,f (H j i))+(∑i ∈ Sᶜ,f (w j i)) := by
      rw [←sum_add_sum_compl S]
      simp only [S,sum_map]
      rfl
    have SS := split id
    change (∑i,w j i)=(∑i,H j i)+(∑i∈Sᶜ,w j i) at SS
    rw [hs j] at SS
    have W (i) : w j i≤1 := by
      rw [←hs j]
      exact single_le_sum (fun k _ => (hw j k).le) (mem_univ i)
    have tail (f : ℝ → ℝ) (hf : ∀ i,0≤f (w j i)) : 0≤∑i∈Sᶜ,f (w j i) :=
      sum_nonneg (fun i _ => hf i)
    have Hs := sum_le_sum (s:=Sᶜ) (fun i _ => show (w j i)^2≤w j i by
      rw [pow_two]; exact mul_le_of_le_one_right (hw j i).le (W i))
    have h' := tail (fun y => y^2) (fun i => sq_nonneg _)
    rw [split (fun x => x^2)]
    constructor <;> linarith only [Hs,h',SS]
  have allsq : Tendsto (fun j => ∑i,(w j i)^2) atTop (𝓝 (∑i,(a i)^2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le head _ (fun j => (bounds j).1) (fun j => (bounds j).2)
    simpa using head.add ((tendsto_const_nhds (x:=(1:ℝ))).sub mass)
  apply (((tendsto_const_nhds (x:=(1:ℝ))).sub allsq).div_const 2).congr
  intro j
  have H := esp_two_moment (w j) univ
  change 2*elementary (w j) 2=(∑i,w j i)^2-∑i,(w j i)^2 at H
  rw [hs j,one_pow] at H
  linarith only [H]

theorem concentrated_rho_floor {d l : ℕ} (hg : 0<l)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,d<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (a : Fin d → ℝ) (has : ∑i,a i=1)
    (hal : ∀i,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (a i)))
    (U : RMat l d) (hU : Parseval U) (p : Fin l → ℝ) (hp : ∀i,0<p i) (hps : ∑i,p i=1)
    (K : ℝ) (strict :
      let C := U*diagonal a*Uᵀ
      ∀i j,K*(C i i*C j j-C i j*C j i)<C i i*p j+C j j*p i)
    (q : ℝ) (hq : q<K*((1-∑i,(a i)^2)/2)) :
    ∀ᶠ j in atTop,q<rho (fun i => (w j i)⁻¹) (k j) := by
  let n (j) := k j+2
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (fun _ => by dsimp [n]; omega) hk
  have X := concentrated_core_lifts hg n hn (fun _ => by dsimp [n]; omega) hd w hw hs ord
    a has hal U hU p hp hps K strict
  have he := concentrated_pair_mass n (fun j => (hd j).le) w hw hs a has hal
  have H : Tendsto (fun j => (k j:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have fra : Tendsto (fun j => (n j:ℝ)/((k j:ℝ)+1)) atTop (𝓝 1) := by
    have T := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop H)
    rw [add_zero] at T
    apply T.congr
    intro j
    dsimp [n]; push_cast; field_simp; ring
  have lim := (fra.const_mul K).mul he
  rw [mul_one] at lim
  filter_upwards [X,(tendsto_order.1 lim).1 q hq] with j hX hq'
  change K*(n j:ℝ)≤x (fun i => (w j i)⁻¹) (k j) at hX
  rw [rho,ExpansionPairs.inverse_pair_mean (w j) (hw j) (hs j),div_div_eq_mul_div]
  refine hq'.trans_le ?_
  have hp' := universal_elementary_positive (show 2≤k j+2 by omega) (w j) (hw j)
  have hk' : 0<(k j:ℝ)+1 := by positivity
  change K*((n j:ℝ)/((k j:ℝ)+1))*elementary (w j) 2 ≤ _
  apply (le_div_iff₀ hk').2
  rw [show K*((n j:ℝ)/((k j:ℝ)+1))*elementary (w j) 2*((k j:ℝ)+1)=
    (K*(n j:ℝ))*elementary (w j) 2 by field_simp]
  exact mul_le_mul_of_nonneg_right hX hp'.le

end VolumePaper.PairEnd

