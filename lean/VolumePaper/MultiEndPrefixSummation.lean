import VolumePaper.MultiEndPrefixQuantitative
import VolumePaper.MultiEndTailBudget
import VolumePaper.MultiEndTailSplit

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

private theorem capped_range_sum (r n : ℕ) {a : ℝ} (nn : 0≤a) :
    (∑j∈range r,if j<n then a else 0)≤n*a := by
  classical
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ nn
  exact_mod_cast (card_le_card (show (range r).filter (fun j => j<n)⊆range n from
    fun j hj => mem_range.mpr (mem_filter.mp hj).2)).trans_eq (card_range n)

private theorem screened_prefix_sum (r N l : ℕ) (F : ℕ→ℝ) {a c B : ℝ}
    (an : 0≤a) (cn : 0≤c) (bn : 0≤B)
    (cap : ∀j<r,F j≤a) (weak : 0<l → ∀j<r,F j≤c)
    (late : ∀j<r,N≤j → 4*l≤j → F j≤B*(1/Real.sqrt (j+1:ℕ))) :
    (∑j∈range r,F j)≤N*a+4*(l:ℝ)*c+2*B*Real.sqrt r := by
  have per (j : ℕ) (jr : j<r) : F j≤(if j<N then a else 0)+(if j<4*l then c else 0)+B*(1/Real.sqrt (j+1:ℕ)) := by
    have n : 0≤B*(1/Real.sqrt (j+1:ℕ)) := by positivity
    by_cases early : j<N
    · rw [if_pos early]
      split_ifs <;> linarith only [cap j jr,n,cn]
    · rw [if_neg early,zero_add]
      by_cases first : j<4*l
      · rw [if_pos first]
        linarith only [weak (by omega) j jr,n]
      · simpa [first] using late j jr (by omega) (by omega)
  have sum := sum_le_sum (s:=range r) (fun j h => per j (mem_range.mp h))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at sum
  have root := mul_le_mul_of_nonneg_left (root_prefix_sum r) bn
  have first := capped_range_sum r N an
  have second := capped_range_sum r (4*l) cn
  push_cast at second
  linarith only [sum,root,first,second]

/-- Once the density budget controls the reserve correction by K, summing
the prescribed-spectrum Gaussian quantiles gives a bound on every initial
tail interval. The bound retains the weak-head cutoff separately. -/
theorem gaussian_prefix_summation {k m : ℕ} (hk : 16≤k) (v : Fin (k+m)→ℝ)
    (vp : ∀j,0<v j) (hs : Antitone v) {W γ K : ℝ} (wp : 0<W) (scale : 1≤γ)
    (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤W) (big : 8*W<(k:ℝ))
    (reserve : 64*γ*(x v k/k)*W≤K) :
    ∃l : ℕ,(l:ℝ)≤2*W ∧ (0<l → ∀j : Fin m,γ*v (j.natAdd k)≤1) ∧
      ∀(N r : ℕ),1024≤N → 8*K≤N → ∀ (_rm : r≤m),16*r≤k →
      ∀F : ℕ→ℝ,∀a c : ℝ,0≤a → 0≤c →
        (∀j<r,F j≤a) → (0<l → ∀j<r,F j≤c) →
        (∀(j : ℕ)(hj : j<r), F j≤v ⟨k+j,by omega⟩) →
        let B := 22000*(x v k/k)*(((l:ℝ)+K)/Real.sqrt N+4)
        (∑j∈range r,F j)≤N*a+4*(l:ℝ)*c+2*B*Real.sqrt r := by
  classical
  obtain ⟨l,ll,weak,quant⟩ := reserved_quantile_budget hk v vp hs wp scale head big
  refine ⟨l,ll,weak,?_⟩
  intro N r large rn rm room F a c an cn cap first atoms
  let q := x v k/(k:ℝ)
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have qn : 0≤q := div_nonneg (universal_x_nonnegative (Nat.le_add_right k m) v vp) kp.le
  have gp : 0<γ := by linarith
  have Kn : 0≤K := (show 0≤64*γ*q*W by positivity).trans reserve
  have rootN := Real.sqrt_pos.mpr (show 0<(N:ℝ) by exact_mod_cast (show 0<N by omega))
  let B := 22000*q*(((l:ℝ)+K)/Real.sqrt N+4)
  have bn : 0≤B := by dsimp only [B]; positivity
  change (∑j∈range r,F j)≤N*a+4*(l:ℝ)*c+2*B*Real.sqrt r
  apply screened_prefix_sum r N l F an cn bn cap first
  intro j jr ne count
  let t := j+1
  let h := ⌈3*Real.sqrt t⌉₊
  have tn : N≤t := by dsimp [t]; omega
  have ht : 4≤t := by omega
  have tp : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have st := Real.sqrt_pos.mpr tp
  have square := Real.sq_sqrt tp.le
  have root : 32≤Real.sqrt (t:ℝ) := by
    apply (Real.le_sqrt (by norm_num) tp.le).mpr
    exact_mod_cast (show 32^2≤t by omega)
  have hslo : 3*Real.sqrt (t:ℝ)≤h := Nat.le_ceil _
  have hshi : (h:ℝ)≤4*Real.sqrt t := by
    have hh := Nat.ceil_lt_add_one (show 0≤3*Real.sqrt (t:ℝ) by positivity)
    change (h:ℝ)<3*Real.sqrt t+1 at hh
    linarith only [hh,root]
  have eighth : 8*(h:ℝ)≤t := by
    have bd := mul_le_mul_of_nonneg_right root st.le
    nlinarith only [bd,hshi,square]
  have leN : (N:ℝ)≤t := by exact_mod_cast tn
  have weakl : 4*(l:ℝ)≤t := by exact_mod_cast (show 4*l≤t by dsimp [t]; omega)
  have num := quant t h ht (by dsimp [t]; omega) (by dsimp [t]; omega)
    (by exact_mod_cast (show (0:ℝ)<h by linarith only [hslo,st])) hslo
  have good : 2*((l:ℝ)+64*γ*q*W+h)≤t := by
    change 64*γ*q*W≤K at reserve
    linarith only [weakl,eighth,leN,rn,reserve]
  have low := num good
  let y := v ⟨k+j,by omega⟩
  have eq : (⟨k+t-1,by dsimp [t]; omega⟩ : Fin (k+m))=⟨k+j,by omega⟩ := Fin.ext (by dsimp [t])
  rw [eq] at low
  change (t:ℝ)*y≤22000*q*((l:ℝ)+64*γ*q*W+h) at low
  have upper := low.trans (mul_le_mul_of_nonneg_left
    (show (l:ℝ)+64*γ*q*W+h≤l+K+4*Real.sqrt t by linarith only [reserve,hshi]) (by positivity))
  have roots := Real.sqrt_le_sqrt leN
  have rootScale : (l:ℝ)+K≤(((l:ℝ)+K)/Real.sqrt N)*Real.sqrt t := by
    calc (l:ℝ)+K = (((l:ℝ)+K)/Real.sqrt N)*Real.sqrt N := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left roots (by positivity)
  have total := upper.trans (mul_le_mul_of_nonneg_left
    (show (l:ℝ)+K+4*Real.sqrt t≤(((l:ℝ)+K)/Real.sqrt N+4)*Real.sqrt t by linarith only [rootScale]) (by positivity))
  apply (atoms j jr).trans
  change y≤B*(1/Real.sqrt t)
  rw [←mul_div_assoc,mul_one,le_div_iff₀ st]
  apply le_of_mul_le_mul_right (a:=Real.sqrt (t:ℝ)) _ st
  dsimp only [B]
  calc y*Real.sqrt t*Real.sqrt t = (t:ℝ)*y := by rw [mul_assoc,←pow_two,square,mul_comm]
       _ ≤ _ := by linarith only [total]

#print axioms gaussian_prefix_summation
end VolumePaper.MultiEnd

