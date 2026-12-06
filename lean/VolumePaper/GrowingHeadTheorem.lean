import VolumePaper.GrowingHeadLimitAssembly
import VolumePaper.GrowingHeadPhysicalUpper
import VolumePaper.FixedEndHomogeneity
import VolumePaper.ExpansionBessel

namespace VolumePaper.ExpansionSpectralMean
open Matrix Filter Finset VolumePaper.Model VolumePaper.Design
open scoped Topology

/-- Theorem 9.2 on the original physical positive spectra. The Bessel
correction is expressed by its defining power series. -/
theorem growing_separated_heads (k m : ℕ → ℕ) (hk : ∀ i,0<k i) (hm : ∀ i,0<m i)
    (v : ∀ i,Fin (k i+m i) → ℝ) (p : ∀ i j,0<v i j)
    (order : ∀ i,Antitone (v i)) (_grows : Tendsto k atTop atTop)
    (S : ℕ → ℝ) (hS : ∀ i,S i=∑ j : Fin (m i),v i (j.natAdd (k i)))
    (A L : ℕ → ℝ) (hA : ∀ i,A i=v i ⟨k i,by have := hm i; omega⟩/S i)
    (hL : ∀ i,L i=v i ⟨k i-1,by have := hk i; omega⟩/S i)
    (diffuse : Tendsto (fun i => (k i:ℝ)*A i) atTop (𝓝 0))
    (sep : Tendsto (fun i => L i/beta (k i)) atTop atTop) :
    let h i := ∑ j : Fin (k i), S i/v i (j.castAdd (m i))
    (Tendsto (fun i => (x (v i) (k i)/S i)/(1+beta (k i))) atTop (𝓝 1)) ∧
    (Tendsto (fun i => rho (v i) (k i)/
      ((1+beta (k i))/((k i:ℝ)+1)*(series (h i) 0/series (h i) 1))) atTop (𝓝 1)) ∧
    (Tendsto h atTop (𝓝 0) → Tendsto (fun i => series (h i) 0/series (h i) 1) atTop (𝓝 1)) ∧
    (Tendsto h atTop atTop →
      Tendsto (fun i => ((series (h i) 0/series (h i) 1)/Real.sqrt (h i))) atTop (𝓝 1)) := by
  let n i := k i+m i
  let h i := ∑ j : Fin (k i), S i/v i (j.castAdd (m i))
  let a (i : ℕ) (j : Fin (n i)) := v i j/S i
  have hs (i) : 0<S i := by
    letI : Nonempty (Fin (m i)) := Fin.pos_iff_nonempty.mp (hm i)
    rw [hS]
    exact sum_pos (fun j _ => p i _) univ_nonempty
  have ap i j : 0<a i j := div_pos (p i j) (hs i)
  have ao (i) : Antitone (a i) := fun _ _ le => div_le_div_of_nonneg_right (order i le) (hs i).le
  have hkn i : k i<n i := by dsimp [n]; have := hm i; omega
  have kp (i) : 1≤k i := hk i
  have Apos (i) : 0<A i := by rw [hA]; exact ap i _
  have Lpos (i) : 0<L i := by rw [hL]; exact ap i _
  have atail i (j : Fin (m i)) : a i (j.natAdd (k i))≤A i := by
    rw [hA]
    apply ao i
    change k i≤k i+j.val
    omega
  have amass i : (∑ j : Fin (m i),a i (j.natAdd (k i)))=1 := by
    simp only [a,←sum_div,←hS i,div_self (hs i).ne']
  have residual := growing_head_residual_of_pool_upper k m kp a ap ao A Apos atail amass diffuse L hL sep
    (fun i N hN => growing_head_physical_upper (hk i) (hm i) hN (a i) (ap i) (Apos i) (atail i) (amass i))
  let H (i) : Finset (Fin (n i)) := univ.map (Fin.castAddEmb (m i))
  have card i : (H i).card=k i := by simp [H]
  have mem (i) (j : Fin (n i)) : j∈H i ↔ j.val<k i := by
    constructor
    · intro b
      obtain ⟨q,_,eq⟩ := mem_map.mp b
      have eqs := congrArg Fin.val eq
      change q.val=j.val at eqs
      exact eqs ▸ q.isLt
    · intro b
      exact mem_map.mpr ⟨⟨j.val,b⟩,mem_univ _,Fin.ext rfl⟩
  have ctail i : (H i)ᶜ=univ.map (Fin.natAddEmb (k i)) := by
    ext j
    simp only [mem_compl,mem,Finset.mem_map,mem_univ,true_and]
    constructor
    · intro q
      refine ⟨⟨j.val-k i,by have := j.isLt; dsimp [n] at *; omega⟩,Fin.ext ?_⟩
      change k i+(j.val-k i)=j.val
      omega
    · rintro ⟨q,e⟩
      have h := congrArg Fin.val e
      change k i+q.val=j.val at h
      omega
  have hahead i j (hj : j∈H i) : L i≤a i j := by
    rw [hL]
    apply ao i
    have h := (mem i j).mp hj
    change j.val≤k i-1
    omega
  have htail i j (hj : j∈(H i)ᶜ) : a i j≤A i := by
    rw [ctail] at hj
    obtain ⟨q,_,rfl⟩ := mem_map.mp hj
    exact atail i q
  have ys := bessel_ratio_from_physical_transfer n k a ap H card kp hkn
    (fun i => by rw [ctail,sum_map]; exact amass i) L A Lpos (fun i => (Apos i).le)
    hahead htail sep diffuse residual
  have sameH (i) : ∑ j∈H i,(a i j)⁻¹=h i := by
    change ∑ j∈univ.map (Fin.castAddEmb (m i)),(a i j)⁻¹=h i
    rw [sum_map]
    simp [a,h,inv_div]
  have scale i : x (a i) (k i)=x (v i) (k i)/S i := by
    have b := VolumePaper.FixedEnd.physical_maximin_scale (hkn i).le (v i) (p i)
      (S i)⁻¹ (inv_pos.mpr (hs i))
    simpa only [a,div_eq_mul_inv,mul_comm] using b
  have rat i : rho (a i) (k i)=rho (v i) (k i) := by
    have mean : y (a i) (k i)=(S i)⁻¹*y (v i) (k i) := by
      simp only [y,a,div_eq_mul_inv,mul_comm _ ((S i)⁻¹),universal_elementary_scale,pow_succ]
      have ep := (universal_elementary_positive (hkn i).le (v i) (p i)).ne'
      field_simp [(hs i).ne',ep]
    change x (a i) (k i)/y (a i) (k i)=x (v i) (k i)/y (v i) (k i)
    rw [show x (a i) (k i)=(S i)⁻¹*x (v i) (k i) by rw [scale,div_eq_mul_inv,mul_comm],
      mean,mul_div_mul_left _ _ (inv_ne_zero (hs i).ne')]
  refine ⟨residual.congr (fun i => by rw [scale]),?_,?_,?_⟩
  · apply ys.congr
    intro i
    dsimp only
    rw [rat,sameH]
  · exact fun h0 => correction_zero.comp h0
  · exact fun hinf => correction_atTop.comp hinf

#print axioms growing_separated_heads

end VolumePaper.ExpansionSpectralMean
