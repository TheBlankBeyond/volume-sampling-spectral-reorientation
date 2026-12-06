import VolumePaper.PairEndInverse
import VolumePaper.PairEndCoverReal

namespace VolumePaper.PairEnd
open VolumePaper.Model Finset Filter
open scoped BigOperators Topology

def inverseMasses {m n : ℕ} (a b c : ℝ) (v : Fin m → ℝ) (u : Fin n → ℝ) :
    Fin (m+n+3) → ℝ := Fin.cons a (Fin.cons b (Fin.cons c (Fin.append v u)))

private theorem mass_sum {m n : ℕ} (f : ℝ → ℝ) (a b c : ℝ) (v : Fin m → ℝ) (u : Fin n → ℝ) :
    ∑ i, f (inverseMasses a b c v u i)=f a+(f b+(f c+((∑ i,f (v i))+(∑ i,f (u i))))) := by
  simp only [inverseMasses,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_add,
    Fin.append_left,Fin.append_right]

/-- A normalized finite inverse spectrum admits the exact reserve-mass bound
with error the largest residual weight, independent of its dimension. -/
theorem reserve_second_moment {m n : ℕ} {a b c δ : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hδ : 0≤δ) (v : Fin m → ℝ) (u : Fin n → ℝ)
    (hv : ∀i, 0≤v i ∧ v i≤c) (hu : ∀i, 0≤u i ∧ u i≤δ)
    (hs : ∑ i, inverseMasses a b c v u i=1) :
    1-a^2-b^2-c^2-(∑ i,v i)*min c (∑ i,v i)-δ ≤
      2*elementary (inverseMasses a b c v u) 2 := by
  let w := inverseMasses a b c v u
  have H := esp_two_moment w univ
  change 2*elementary w 2=(∑ i, w i)^2-∑ i, (w i)^2 at H
  change ∑ i, w i=1 at hs
  rw [hs,one_pow] at H
  have Hs := mass_sum id a b c v u
  change ∑ i,w i=a+(b+(c+((∑i,v i)+(∑i,u i)))) at Hs
  rw [hs] at Hs
  have HH := mass_sum (fun x => x^2) a b c v u
  change ∑ i,(w i)^2=_ at HH
  rw [HH] at H
  have hv0 : 0≤∑i,v i := sum_nonneg (fun i _ => (hv i).1)
  have hu1 : (∑i,u i)≤1 := by linarith only [Hs,ha,hb,hc,hv0]
  have sV : (∑i,(v i)^2) ≤ (∑i,v i)*min c (∑i,v i) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have ht : v i≤∑j,v j := single_le_sum (fun j _ => (hv j).1) (mem_univ i)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (le_min (hv i).2 ht) (hv i).1
  have sU : (∑i,(u i)^2) ≤ δ := calc
    _ ≤ ∑i,u i*δ := sum_le_sum (fun i _ => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hu i).2 (hu i).1)
    _ = (∑i,u i)*δ := by rw [sum_mul]
    _ ≤ δ := mul_le_of_le_one_left hδ hu1
  change _≤2*elementary w 2
  linarith only [sV,sU,H]

/-- Passing to a convergent reserve profile requires only that the largest
unreserved weight tend to zero. Both the finite and limiting means are actual
elementary symmetric means of the given spectrum. -/
theorem limiting_reserve_moment {m n : ℕ → ℕ} (a b c δ : ℕ → ℝ)
    (v : ∀j, Fin (m j) → ℝ) (u : ∀j, Fin (n j) → ℝ)
    (hn : ∀j, 0≤a j ∧ 0≤b j ∧ 0≤c j ∧ 0≤δ j)
    (hv : ∀j i, 0≤v j i ∧ v j i≤c j) (hu : ∀j i, 0≤u j i ∧ u j i≤δ j)
    (hs : ∀j, ∑i,inverseMasses (a j) (b j) (c j) (v j) (u j) i=1)
    {a' b' c' W E : ℝ} (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b'))
    (hc : Tendsto c atTop (𝓝 c')) (hδ : Tendsto δ atTop (𝓝 0))
    (hw : Tendsto (fun j => ∑i,v j i) atTop (𝓝 W))
    (he : Tendsto (fun j => elementary (inverseMasses (a j) (b j) (c j) (v j) (u j)) 2)
      atTop (𝓝 E)) :
    1-a'^2-b'^2-c'^2-W*min c' W≤2*E := by
  have hh := (((((tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2)).sub
    (hb.pow 2)).sub (hc.pow 2)).sub (hw.mul (hc.min hw))).sub hδ
  rw [sub_zero] at hh
  exact le_of_tendsto_of_tendsto' hh (he.const_mul 2) (fun j =>
    reserve_second_moment (hn j).1 (hn j).2.1 (hn j).2.2.1 (hn j).2.2.2
      (v j) (u j) (hv j) (hu j) (hs j))

/-- If the reserve consists of larger residual weights, every remaining
coordinate has vanishing size as soon as the reserve count diverges. -/
theorem diffuse_after_reserve {m n : ℕ} {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (v : Fin m → ℝ) (u : Fin n → ℝ) (hu : ∀j,0≤u j)
    (ho : ∀i j,u j≤v i) (hs : ∑i,inverseMasses a b c v u i=1) (j : Fin n) :
    u j≤((m:ℝ)+1)⁻¹ := by
  have ht := mass_sum id a b c v u
  change ∑i,inverseMasses a b c v u i=a+(b+(c+((∑i,v i)+(∑i,u i)))) at ht
  rw [hs] at ht
  have hU : u j≤∑i,u i := single_le_sum (fun i _ => hu i) (mem_univ j)
  have hV : (m:ℝ)*u j≤∑i,v i := by
    simpa using (sum_le_sum (s:=(univ : Finset (Fin m))) (fun i _ => ho i j))
  rw [←one_div]
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hV,hU,ht,ha,hb,hc]

/-- Taking any diverging number of the largest residual weights yields the
required second moment bound on actual convergent normalized spectra. -/
theorem sorted_limiting_reserve_moment {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (a b c : ℕ → ℝ) (v : ∀j, Fin (m j) → ℝ) (u : ∀j, Fin (n j) → ℝ)
    (hn : ∀j, 0≤a j ∧ 0≤b j ∧ 0≤c j) (hv : ∀j i, 0≤v j i ∧ v j i≤c j)
    (hu : ∀j i, 0≤u j i) (ho : ∀j i k, u j k≤v j i)
    (hs : ∀j, ∑i,inverseMasses (a j) (b j) (c j) (v j) (u j) i=1)
    {a' b' c' W E : ℝ} (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b'))
    (hc : Tendsto c atTop (𝓝 c')) (hw : Tendsto (fun j => ∑i,v j i) atTop (𝓝 W))
    (he : Tendsto (fun j => elementary (inverseMasses (a j) (b j) (c j) (v j) (u j)) 2)
      atTop (𝓝 E)) :
    1-a'^2-b'^2-c'^2-W*min c' W≤2*E := by
  let δ := fun j => ((m j:ℝ)+1)⁻¹
  have hM : Tendsto (fun j => (m j:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hm).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  exact limiting_reserve_moment a b c δ v u
    (fun j => ⟨(hn j).1,(hn j).2.1,(hn j).2.2,by dsimp [δ]; positivity⟩) hv
    (fun j i => ⟨hu j i,diffuse_after_reserve (hn j).1 (hn j).2.1 (hn j).2.2
      (v j) (u j) (hu j) (ho j) (hs j) i⟩) hs ha hb hc (tendsto_inv_atTop_zero.comp hM) hw he

end VolumePaper.PairEnd

