import VolumePaper.MultiEndHarmonicMass
import VolumePaper.MultiEndFiniteScreen

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

noncomputable def tailWeight {k m : ℕ} (v : Fin (k+m)→ℝ) :=
  ∑j : Fin m,v (j.natAdd k)/(1+v (j.natAdd k))

theorem tail_weight_comparison {k m : ℕ} (hm : 0<m) (v : Fin (k+m)→ℝ)
    (vp : ∀j,0<v j) (hs : Antitone v) :
    0<tailWeight v ∧ tailWeight v≤∑j : Fin m,v (j.natAdd k) ∧
      (∑j : Fin m,v (j.natAdd k))≤(1+v ⟨k,by omega⟩)*tailWeight v := by
  classical
  have pos (j : Fin m) : 0<v (j.natAdd k)/(1+v (j.natAdd k)) :=
    div_pos (vp _) (by linarith only [vp (j.natAdd k)])
  refine ⟨sum_pos (fun j _ => pos j) ⟨⟨0,hm⟩,mem_univ _⟩,?_,?_⟩
  · exact sum_le_sum (fun j _ => div_le_self (vp _).le (by linarith only [vp (j.natAdd k)]))
  · rw [tailWeight,mul_sum]
    apply sum_le_sum
    intro j _
    have base : v (j.natAdd k)≤v ⟨k,by omega⟩ := hs (by change k≤k+j.val; omega)
    have ee := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) base) (pos j).le
    rwa [mul_comm (1+v (j.natAdd k)),div_mul_cancel₀ _ (by linarith only [vp (j.natAdd k)])] at ee

/-- At every aspect, the product of the normalized physical budget with
the tail inclusion mass stays bounded on the small-count scale. -/
theorem coarse_weight_screen {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m)→ℝ) (vp : ∀j,0<v j) (hs : Antitone v) (norm : elementary v (k+1)=elementary v k)
    {A : ℝ} (ap : 0<A) (budget : x v k/(k:ℝ)≤A/Real.sqrt (min k m:ℕ)) :
    let b := min k m
    tailWeight v≤2+10*A*Real.sqrt b ∧ (x v k/k)*tailWeight v≤2*A+10*A^2 := by
  let b := min k m
  have bp : 0<b := by dsimp [b]; omega
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have sq := Real.sq_sqrt br.le
  have sp := Real.sqrt_pos.mpr br
  have s1 : 1≤Real.sqrt (b:ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast bp
  let W := tailWeight v
  have wn := (tail_weight_comparison hm v vp hs).1.le
  have hn := universal_x_nonnegative (Nat.le_add_right k m) v vp
  have qn : 0≤x v k/(k:ℝ) := div_nonneg hn kp.le
  have hsq : (x v k/(k:ℝ))*Real.sqrt b≤A := (le_div_iff₀ sp).mp budget
  have c : W≤2+10*A*Real.sqrt b := by
    by_cases small : W<2
    · linarith only [small,mul_nonneg ap.le sp.le]
    by_cases thin : m≤k
    · have e : b=m := min_eq_right thin
      have low := harmonic_tail_weight_bound hk hm v vp hs norm (le_of_not_gt small)
      change (k:ℝ)*W≤10*m*x v k at low
      have trans : W≤10*(x v k/k)*m := by
        apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
        calc (k:ℝ)*W ≤ _ := low
             _ = _ := by field_simp <;> ring
      have bb := mul_le_mul_of_nonneg_right hsq sp.le
      nlinarith only [trans,bb,show (x v k/k)*Real.sqrt b*Real.sqrt b=(x v k/k)*m by
        rw [mul_assoc,←pow_two,sq,e]]
    · have e : b=k := min_eq_left (by omega)
      have lo : (∑j : Fin m,v (j.natAdd k))≤x v k := by
        apply x_lower_of_orientation (by omega) v vp 1 (by simp [Orthogonal,Parseval])
        exact fun I hi => pca_tail_floor v vp hs 1 (by simp [Orthogonal,Parseval]) I hi
      have wH := (tail_weight_comparison hm v vp hs).2.1.trans lo
      have bb := mul_le_mul_of_nonneg_right hsq sp.le
      have eq : (x v k/k)*Real.sqrt b*Real.sqrt b=x v k := by
        rw [mul_assoc,←pow_two,sq,e,div_mul_cancel₀ _ kp.ne']
      change W≤x v k at wH
      nlinarith only [bb,eq,wH,mul_nonneg ap.le sp.le]
  refine ⟨c,?_⟩
  have aq : x v k/k≤A := (le_mul_of_one_le_right qn s1).trans hsq
  have prod := mul_le_mul_of_nonneg_left c qn
  have area := mul_le_mul_of_nonneg_left hsq ap.le
  nlinarith only [prod,aq,area]

/-- The first tail height goes to zero as the normalized physical budget
does, provided the head exclusion mass is bounded. -/
theorem first_tail_budget {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m)→ℝ) (vp : ∀j,0<v j) (hs : Antitone v) (norm : elementary v (k+1)=elementary v k) :
    let a := v ⟨k,by omega⟩
    let W := tailWeight v
    (k+1:ℝ)*a≤x v k*(W*(1+a)+1) := by
  let a := v ⟨k,by omega⟩
  let W := tailWeight v
  have ap : 0<a := vp _
  let e := (@finSumFinEquiv (k+1) (m-1)).trans (finCongr (by omega : (k+1)+(m-1)=k+m))
  have low := harmonic_core_count (k:=k) (d:=1) (by omega : k+m=k+1+(m-1)) (by decide) e v vp
  simp only [Nat.cast_one,one_mul,Nat.cast_add] at low
  have bounds (i : Fin k) : (v (i.castAdd m))⁻¹≤(1+a⁻¹)*(1/(1+v (i.castAdd m))) := by
    have h := vp (i.castAdd m)
    have z := inv_anti₀ ap (hs (show i.castAdd m ≤ (⟨k,by omega⟩ : Fin (k+m)) by change i.val≤k; have := i.isLt; omega))
    apply le_of_mul_le_mul_right (a:=1+v (i.castAdd m)) _ (by linarith)
    rw [mul_assoc,div_mul_cancel₀ _ (by linarith),mul_one,mul_add,mul_one,inv_mul_cancel₀ h.ne']
    linarith only [z]
  have sum := sum_le_sum (s:=univ) (fun i _ => bounds i)
  rw [←mul_sum] at sum
  have head := normalized_exclusion_budget hk hm v vp norm
  change _≤W at head
  have bound := sum.trans (mul_le_mul_of_nonneg_left head (by positivity))
  have id1 (i : Fin k) : e (.inl (i.castAdd 1))=i.castAdd m := Fin.ext rfl
  have id2 (i : Fin 1) : v (e (.inl (i.natAdd k)))=a := by
    have : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [Fin.sum_univ_add] at low
  simp only [id1,id2,sum_const,card_univ,Fintype.card_fin,Nat.cast_one,one_nsmul] at low
  have hn := universal_x_nonnegative (Nat.le_add_right k m) v vp
  have major := low.trans (mul_le_mul_of_nonneg_left (add_le_add bound (le_refl a⁻¹)) hn)
  have h := mul_le_mul_of_nonneg_right major ap.le
  change (k+1:ℝ)*a≤x v k*(W*(1+a)+1)
  convert h using 1
  field_simp; ring

#print axioms coarse_weight_screen
#print axioms first_tail_budget
end VolumePaper.MultiEnd

