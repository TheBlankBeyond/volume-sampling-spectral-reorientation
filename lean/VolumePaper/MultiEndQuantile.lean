import VolumePaper.MultiEndOrder
import VolumePaper.MultiEndLocalization

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- The actual finite floor on a positive prefix and the global physical
budget imply the manuscript's quantile inequality. The adjacent-ESP
inequality, physical embedding, and deletion count are proved internally. -/
theorem prefix_floor_to_quantile_constant {K : ℝ} (hK : 0<K) {k t m b : ℕ} (hk : 0<k) (ht : 0<t) (hb : 0<b)
    (v : Fin ((k+t)+m) → ℝ) (hv : ∀ i,0<v i)
    (hn : elementary v (k+1)=elementary v k) (a u : ℝ) (ha : 0<a) (hu : 0<u)
    (hmin : ∀ i : Fin (k+t), u≤v (i.castAdd m))
    (hbudget : x v k ≤ a*(k+1)/Real.sqrt b)
    (hfloor : 1/(K*Real.sqrt t) ≤ rho (fun i : Fin (k+t) => v (i.castAdd m)) k) :
    let V := ∑ i : Fin k, 1/(1+v ((i.castAdd t).castAdd m))
    u*(Real.sqrt ((b:ℝ)*t)/(K*a)-V) ≤ 2*V+1 := by
  let f : Fin (k+t) ↪ Fin ((k+t)+m) := ⟨fun i => i.castAdd m,
    fun i j eq => Fin.ext (congrArg (fun z : Fin ((k+t)+m) => z.val) eq)⟩
  let w := v ∘ f
  let Z := elementary w (k+1)
  let D := elementary w k
  let V := ∑ i : Fin k, 1/(1+w (i.castAdd t))
  have hw (i) : 0<w i := hv _
  have hZ : 0<Z := universal_elementary_positive (by omega) w hw
  have hD : 0<D := universal_elementary_positive (by omega) w hw
  have hY := universal_y_positive (by omega : k<k+t) w hw
  have kpos : 0<(k:ℝ)+1 := by positivity
  have sb : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hb)
  have st : 0<Real.sqrt (t:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  have hcount := prefix_quantile_count hk ht w u hu hmin
    (prefix_adjacent_quotient hk (by omega) f v hv hn.le)
  change (t:ℝ)*D/Z ≤ V+(2*V+1)/u at hcount
  have subgame : x w k ≤ x v k :=
    prefix_subgame (by omega) rfl finSumFinEquiv v hv
  change 1/(K*Real.sqrt t) ≤ x w k/y w k at hfloor
  have h := ((le_div_iff₀ hY).mp hfloor).trans (subgame.trans hbudget)
  change 1/(K*Real.sqrt t)*((k+1:ℝ)*Z/D) ≤ a*(k+1)/Real.sqrt b at h
  have hz : Z*Real.sqrt b ≤ (K*a*Real.sqrt t)*D := by
    field_simp at h
    linarith only [h]
  have rootGap : Real.sqrt ((b:ℝ)*t)/(K*a) ≤ (t:ℝ)*D/Z := by
    rw [Real.sqrt_mul (Nat.cast_nonneg b)]
    apply (div_le_div_iff₀ (by positivity) hZ).mpr
    have mult := mul_le_mul_of_nonneg_right hz st.le
    have sq := Real.sq_sqrt (Nat.cast_nonneg t)
    calc
      Real.sqrt (b:ℝ)*Real.sqrt t*Z = Z*Real.sqrt b*Real.sqrt t := by ring
      _ ≤ K*a*Real.sqrt t*D*Real.sqrt t := mult
      _ = (Real.sqrt (t:ℝ))^2*D*(K*a) := by ring
      _ = (t:ℝ)*D*(K*a) := by rw [sq]
  have h' : Real.sqrt ((b:ℝ)*t)/(K*a)-V ≤ (2*V+1)/u := by
    linarith only [rootGap.trans hcount]
  change u*(Real.sqrt ((b:ℝ)*t)/(K*a)-V) ≤ 2*V+1
  simpa only [mul_comm u] using (le_div_iff₀ hu).mp h'

theorem prefix_floor_to_quantile {k t m b : ℕ} (hk : 0<k) (ht : 0<t) (hb : 0<b)
    (v : Fin ((k+t)+m) → ℝ) (hv : ∀ i,0<v i)
    (hn : elementary v (k+1)=elementary v k) (a u : ℝ) (ha : 0<a) (hu : 0<u)
    (hmin : ∀ i : Fin (k+t), u≤v (i.castAdd m))
    (hbudget : x v k ≤ a*(k+1)/Real.sqrt b)
    (hfloor : 1/(2000*Real.sqrt t) ≤ rho (fun i : Fin (k+t) => v (i.castAdd m)) k) :
    let V := ∑ i : Fin k, 1/(1+v ((i.castAdd t).castAdd m))
    u*(Real.sqrt ((b:ℝ)*t)/(2000*a)-V) ≤ 2*V+1 :=
  prefix_floor_to_quantile_constant (by norm_num : (0:ℝ)<2000) hk ht hb v hv hn a u ha hu hmin hbudget hfloor

#print axioms prefix_floor_to_quantile
end VolumePaper.MultiEnd
