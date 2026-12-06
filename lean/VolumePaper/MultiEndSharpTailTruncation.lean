import VolumePaper.MultiEndPrefixAll
import VolumePaper.MultiEndTailSplit
import VolumePaper.MultiEndPhysicalLocalization
import VolumePaper.MultiEndWeightedPositive

namespace VolumePaper.MultiEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology
noncomputable section

/-- Heavy-coordinate mass in a decreasing physical tail under the
verified inverse-square-root prefix bound. The finite quotient is exact. -/
theorem heavy_prefix_of_quantiles {m b q : ℕ} (bp : 0<b) (bm : b≤m) (qp : 0<q)
    (K : ℝ) (K0 : 0≤K) (v : Fin m→ℝ) (vp : ∀i,0≤v i) (ord : Antitone v)
    (quant : ∀ j : Fin m,j.val<b → v j≤K/Real.sqrt ((b:ℝ)*(j.val+1:ℕ))) :
    (∑j : Fin m,if K*Real.sqrt q/(b:ℝ)<v j then v j else 0)≤2*K/Real.sqrt q := by
  classical
  let a := b/q
  have ab : a≤b := Nat.div_le_self _ _
  have am := ab.trans bm
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  let S := Real.sqrt (b:ℝ)
  let Q := Real.sqrt (q:ℝ)
  have Sp : 0<S := Real.sqrt_pos.2 br
  have Qp : 0<Q := Real.sqrt_pos.2 qr
  have Q1 : 1≤Q := Real.one_le_sqrt.2 (by exact_mod_cast qp)
  have squares : S*S=(b:ℝ) := Real.mul_self_sqrt br.le
  have largeIndices (j : Fin m) (hj : a≤j.val) : v j≤K*Q/(b:ℝ) := by
    by_cases small : j.val<b
    · have hn : b<(j.val+1)*q := (Nat.div_lt_iff_lt_mul qp).mp (by dsimp [a] at hj;omega)
      have h : (b:ℝ)≤((j.val+1:ℕ):ℝ)*(q:ℝ) := by exact_mod_cast hn.le
      have rp : 0<Real.sqrt ((j.val+1:ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
      have h' := Real.sqrt_le_sqrt h
      rw [Real.sqrt_mul (by positivity : 0≤((j.val+1:ℕ):ℝ))] at h'
      change S≤Real.sqrt ((j.val+1:ℕ):ℝ)*Q at h'
      have up := mul_le_mul_of_nonneg_left h' Sp.le
      rw [squares] at up
      have H : (b:ℝ)≤Q*Real.sqrt ((b:ℝ)*(j.val+1:ℕ)) := by
        rw [Real.sqrt_mul br.le]
        exact up.trans_eq (by dsimp [S];ring)
      exact (quant j small).trans ((div_le_div_iff₀ (by positivity) br).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left H K0]))
    · let i : Fin m := ⟨b-1,by omega⟩
      have z := quant i (by dsimp [i];omega)
      have iE : i.val+1=b := by dsimp [i]; omega
      rw [iE,Real.sqrt_mul br.le,show Real.sqrt b*Real.sqrt b=(b:ℝ) from squares] at z
      exact (ord (show i≤j by change b-1≤j.val;omega)).trans (z.trans
        (div_le_div_of_nonneg_right (by nlinarith only [K0,Q1,mul_nonneg K0 (sub_nonneg.mpr Q1)]) br.le))
  let f := extendedTail v
  have extendQuant (j : ℕ) (hj : j<a) : f j≤K/Real.sqrt ((b:ℝ)*(j+1:ℕ)) := by
    have jm : j<m := hj.trans_le am
    simpa [f,extendedTail,jm] using quant ⟨j,jm⟩ (hj.trans_le ab)
  have pref := (prefix_and_window (a:=a) (n:=0) bp K0 f (extended_tail_antitone v vp ord)
    extendQuant).1
  have filterEq : univ.filter (fun j : Fin m => j.val<a) = (univ : Finset (Fin a)).map (Fin.castLEEmb am) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨j.val,h⟩,Fin.ext rfl⟩
    · rintro ⟨i,rfl⟩
      exact i.isLt
  have split : (∑j : Fin m,if K*Q/(b:ℝ)<v j then v j else 0)≤
      ∑j : Fin m,if j.val<a then v j else 0 := by
    apply sum_le_sum
    intro j _
    by_cases ji : j.val<a
    · simp only [if_pos ji];split <;> first | exact le_rfl | exact vp j
    · simp only [if_neg ji,if_neg (not_lt_of_ge (largeIndices j (le_of_not_gt ji))),le_refl]
  have sumEq : (∑j : Fin m,if j.val<a then v j else 0)=
      ∑ j ∈ univ.filter (fun j : Fin m => j.val<a),v j := by
    symm
    rw [Finset.sum_filter]
  rw [sumEq,filterEq,sum_map] at split
  have scale : Real.sqrt (a:ℝ)*Q≤S := by
    rw [←Real.sqrt_mul (Nat.cast_nonneg a)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_mul_le_self b q)
  have final : 2*K*Real.sqrt a/S≤2*K/Q := by
    apply (div_le_div_iff₀ Sp Qp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left scale (show 0≤2*K by positivity)]
  have prefReal : (∑j : Fin a,v (Fin.castLEEmb am j))≤2*K*Real.sqrt a/S := by
    rw [←Fin.sum_univ_eq_sum_range] at pref
    simpa [f,extendedTail,show ∀ i : Fin a,i.val<m from fun i=>i.isLt.trans_le am] using pref
  exact split.trans (prefReal.trans final)

/-- No normalized positive spectrum at a bounded square-root performance
scale can put appreciable tail mass above a sufficiently large constant
times the inverse smaller count. The conclusion is uniform in both
selection and omission dimensions. -/
theorem sharp_tail_truncation {A ε : ℝ} (Ap : 0<A) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∃ d : ℕ,∀ k m : ℕ,d≤min k m →
      ∀v : Fin (k+m)→ℝ,(∀i,0<v i) → Antitone v →
      elementary v (k+1)=elementary v k →
      Real.sqrt (min k m:ℕ)*rho v k≤A →
      (∑j : Fin m,if C/((min k m:ℕ):ℝ)<v (j.natAdd k) then v (j.natAdd k) else 0)≤ε := by
  obtain ⟨M,_,Mp,_,d₀,localize⟩ := normalized_physical_localization Ap
  obtain ⟨D,Dp,floor⟩ := weighted_lower_controls_floor (by norm_num : (0:ℝ)<1/200000000)
    physical_weighted_lower
  let K := 2*D*A*(2*M+1)
  have Kp : 0<K := by dsimp [K]; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*K/ε)^2+1)
  have qp : 0<q := by exact_mod_cast (show 0<(q:ℝ) by linarith only [hq,sq_nonneg (2*K/ε)])
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have qr' : 0<Real.sqrt (q:ℝ) := Real.sqrt_pos.2 qr
  have ck : 2*K/Real.sqrt (q:ℝ)≤ε := by
    apply (div_le_iff₀ qr').mpr
    rw [mul_comm ε]
    exact (div_le_iff₀ ep).mp ((Real.le_sqrt (by positivity) qr.le).mpr (by linarith only [hq]))
  obtain ⟨d₁,hd₁⟩ := exists_nat_gt (((2*D)*A*M)^2+1)
  refine ⟨K*Real.sqrt q,by positivity,max d₀ d₁,?_⟩
  intro k m hn v vp order norm afford
  let b := min k m
  have cut₀ : d₀≤b := (le_max_left _ _).trans hn
  have cut₁ : d₁≤b := (le_max_right _ _).trans hn
  have br : 0<(b:ℝ) := by
    have cut : (d₁:ℝ)≤b := by exact_mod_cast cut₁
    linarith only [hd₁,cut,sq_nonneg ((2*D)*A*M)]
  have bp : 0<b := by exact_mod_cast br
  have hk : 0<k := bp.trans_le (min_le_left _ _)
  have hm : 0<m := bp.trans_le (min_le_right _ _)
  have ek := universal_elementary_positive (by omega : k≤k+m) v vp
  have den : y v k=(k+1:ℝ) := by simp [y,norm,ek.ne']
  have make : x v k≤A*((k:ℝ)+1)/Real.sqrt b := by
    change Real.sqrt (b:ℝ)*rho v k≤A at afford
    rw [rho,den,←mul_div_assoc,div_le_iff₀ (by positivity : 0<(k:ℝ)+1)] at afford
    exact (le_div_iff₀ (Real.sqrt_pos.2 br)).mpr (by simpa only [mul_comm] using afford)
  have tail := (localize k m cut₀ v vp order norm afford).1
  have heads := (normalized_mass_bounds hk hm v vp norm).2.trans tail
  have cut : (d₁:ℝ)≤b := by exact_mod_cast cut₁
  have enough : (2*D)*A*M≤Real.sqrt b :=
    (Real.le_sqrt (by positivity) br.le).mpr (by linarith only [hd₁,cut])
  have quant := uniform_prefix_quantiles_constant Dp hk rfl bp v vp order norm Ap heads make enough floor
  exact (heavy_prefix_of_quantiles bp (min_le_right _ _) qp K Kp.le
    (fun j : Fin m=>v (j.natAdd k)) (fun _=>(vp _).le)
    (fun i j h => order (show i.natAdd k≤j.natAdd k by change k+i.val≤k+j.val; omega)) quant).trans ck

#print axioms sharp_tail_truncation
end
end VolumePaper.MultiEnd
