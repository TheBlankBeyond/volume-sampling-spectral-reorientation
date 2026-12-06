import VolumePaper.PairEndPrimaryOff

namespace VolumePaper.PairEnd
open Filter
open scoped Topology

structure BadPair (T a b c : ℝ) : Prop where
  cap : 0≤T
  first : 1≤T*a
  second : 1≤T*b
  pair : a+b≤T*(a*b-c^2)

namespace BadPair

theorem positive {T a b c : ℝ} (H : BadPair T a b c) :
    0<T ∧ 0<a ∧ 0<b ∧ 0<a*b-c^2 := by
  have ha : 0<T*a := zero_lt_one.trans_le H.first
  have hb : 0<T*b := zero_lt_one.trans_le H.second
  have a' := pos_of_mul_pos_right ha H.cap
  have b' := pos_of_mul_pos_right hb H.cap
  exact ⟨pos_of_mul_pos_left ha a'.le,a',b',
    pos_of_mul_pos_right ((add_pos a' b').trans_le H.pair) H.cap⟩

theorem mono {T U a b c : ℝ} (H : BadPair T a b c) (h : T≤U) : BadPair U a b c := by
  obtain ⟨_,ha,hb,hd⟩ := H.positive
  exact ⟨H.cap.trans h,H.first.trans (mul_le_mul_of_nonneg_right h ha.le),
    H.second.trans (mul_le_mul_of_nonneg_right h hb.le),H.pair.trans (mul_le_mul_of_nonneg_right h hd.le)⟩

theorem closed {T a b c : ℕ → ℝ} {U A B C : ℝ}
    (ht : Tendsto T atTop (𝓝 U)) (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C))
    (H : ∀ᶠ j in atTop,BadPair (T j) (a j) (b j) (c j)) : BadPair U A B C := by
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht (H.mono (fun _ h => h.cap)),?_,?_,?_⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (ht.mul ha) (H.mono fun _ h => h.first)
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (ht.mul hb) (H.mono fun _ h => h.second)
  · exact le_of_tendsto_of_tendsto (ha.add hb) (ht.mul ((ha.mul hb).sub (hc.pow 2))) (H.mono fun _ h => h.pair)

theorem cross_impossible {T d f o den num : ℝ} (hd : 0≤den)
    (hcross : num*(d*f-o^2)≤den*(d+f)) (hstrict : T*den<num) : ¬BadPair T d f o := by
  intro H
  have hp := H.positive.2.2.2
  have h₁ := mul_lt_mul_of_pos_right hstrict hp
  have h₂ := mul_le_mul_of_nonneg_left H.pair hd
  linarith only [h₁,hcross,h₂]

theorem same_impossible {T a u c x : ℝ} (hc : 0≤c) (hca : c≤a)
    (hu : 0≤u) (hua : u≤a) (hx : |x|≤u) (hstrict : 2*T*a*u<a+u) :
    ¬BadPair T (c+u) (c+u) (c+x) := by
  intro H
  have hp := H.positive
  have hh := primary_same_group_merit hc hca hu hua hx
  have h₁ := mul_le_mul_of_nonneg_left hh H.cap
  have h₂ := mul_le_mul_of_nonneg_left H.pair (add_nonneg (hc.trans hca) hu)
  have h₃ := mul_lt_mul_of_pos_right hstrict hp.2.1
  nlinarith only [h₁,h₂,h₃]

theorem secondary_impossible {T V o : ℝ} (hstrict : T*V<2) : ¬BadPair T V V o := by
  intro H
  have hp := H.positive
  have h₁ := mul_lt_mul_of_pos_right hstrict hp.2.1
  nlinarith only [h₁,H.pair,mul_nonneg H.cap (sq_nonneg o)]

theorem mixed_impossible {T D V o a : ℝ} (hd : D≤a) (hstrict : T*a*V<a+V) :
    ¬BadPair T D V o := by
  intro H
  obtain ⟨_,hD,hV,_⟩ := H.positive
  have h₁ := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr H.second)
  nlinarith only [h₁,H.pair,hstrict,mul_nonneg H.cap (sq_nonneg o)]

theorem swap {T D F o : ℝ} (H : BadPair T D F o) : BadPair T F D o := by
  refine ⟨H.cap,H.second,H.first,?_⟩
  simpa only [add_comm F D,mul_comm F D] using H.pair

theorem relax {T D F o D' F' o' : ℝ} (H : BadPair T D F o) (hd : D≤D') (hf : F≤F')
    (ho : |o'|≤|o|) : BadPair T D' F' o' := by
  have h₁ := mul_le_mul_of_nonneg_left hd H.cap
  have h₂ := mul_le_mul_of_nonneg_left hf H.cap
  have h₃ := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr H.second)
  have h₄ := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr (H.first.trans h₁))
  have h₅ : o'^2≤o^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg o') ho 2
  have h₆ := mul_le_mul_of_nonneg_left h₅ H.cap
  exact ⟨H.cap,H.first.trans h₁,H.second.trans h₂,by nlinarith only [H.pair,h₃,h₄,h₆]⟩

end BadPair
end VolumePaper.PairEnd
