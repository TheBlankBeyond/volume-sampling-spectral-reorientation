import VolumePaper.MultiEndLocalization
import VolumePaper.MultiEndReserve
import VolumePaper.UniversalInfimum

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- The natural normalized head exclusion budget is the sum of the
inclusion weights of all tail axes. -/
theorem normalized_exclusion_budget {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m)→ℝ) (vp : ∀j,0<v j) (norm : elementary v (k+1)=elementary v k) :
    (∑i : Fin k,1/(1+v (i.castAdd m)))≤∑j : Fin m,v (j.natAdd k)/(1+v (j.natAdd k)) := by
  have hs := ExpansionMultilevel.normalized_exclusion_sum hk (by omega) v vp norm
  rw [Fin.sum_univ_add,show k+m-k=m by omega] at hs
  have eq (j : Fin m) : v (j.natAdd k)/(1+v (j.natAdd k))=1-1/(1+v (j.natAdd k)) := by
    field_simp [show 1+v (j.natAdd k)≠0 by linarith only [vp (j.natAdd k)]]
    ring
  simp_rw [eq]
  rw [sum_sub_distrib]
  simpa using (show (∑i : Fin k,1/(1+v (i.castAdd m)))≤(m:ℝ)-∑j : Fin m,1/(1+v (j.natAdd k)) by linarith only [hs])

/-- Equalize the reciprocal diagonal on an arbitrary physical core. Every
selection leaves at least d of its axes in the complementary minor. -/
theorem harmonic_core_count {n k d u : ℕ} (dim : n=(k+d)+u) (dp : 0<d)
    (e : Fin (k+d) ⊕ Fin u ≃ Fin n) (v : Fin n→ℝ) (vp : ∀j,0<v j) :
    (d:ℝ)*(k+d:ℕ)≤x v k*(∑i : Fin (k+d),(v (e (.inl i)))⁻¹) := by
  classical
  let w (i : Fin (k+d)) := v (e (.inl i))
  let S := ∑i,(w i)⁻¹
  have nz : Nonempty (Fin (k+d)) := ⟨⟨0,by omega⟩⟩
  have sp : 0<S := sum_pos (fun i _ => inv_pos.mpr (vp _)) univ_nonempty
  let a := S/(k+d:ℕ)
  have kp : (0:ℝ)<(k+d:ℕ) := by exact_mod_cast (show 0<k+d by omega)
  have ap : 0<a := div_pos sp kp
  have diag : (∑i,(w i)⁻¹)=(k+d:ℕ)*a := by
    change S=(k+d:ℕ)*(S/(k+d:ℕ))
    field_simp
  obtain ⟨O,ho,bal⟩ := orientation_constant_diagonal (fun i => (w i)⁻¹) a diag
  let K := orientation w O
  have pd := orientation_posDef w (fun _ => vp _) O ho
  have lower : (d:ℝ)*a⁻¹≤x w k := by
    apply x_lower_of_orientation (by omega) w (fun _ => vp _) O ho
    intro I ic
    have ent (i : Fin (k+d)) : K⁻¹ i i=a := by
      dsimp only [K]
      rw [inverse_orientation O ho w (fun j => (vp _).ne')]
      exact bal i
    have cert := reciprocal_diagonal_sum_le_residual K pd I
    simpa [ent,card_compl,ic] using cert
  have pref := prefix_subgame (by omega : k≤k+d) dim e v vp
  have net := lower.trans pref
  change (d:ℝ)*(k+d:ℕ)≤x v k*S
  dsimp only [a] at net
  rwa [inv_div,←mul_div_assoc,div_le_iff₀ sp] at net

/-- A bounded physical optimum controls the normalized tail inclusion
mass even when k greatly exceeds the number of omitted coordinates. -/
theorem harmonic_tail_weight_bound {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m)→ℝ) (vp : ∀j,0<v j) (hs : Antitone v)
    (norm : elementary v (k+1)=elementary v k) :
    let W := ∑j : Fin m,v (j.natAdd k)/(1+v (j.natAdd k))
    2≤W → (k:ℝ)*W≤10*(m:ℝ)*x v k := by
  classical
  let F (j : Fin m) := v (j.natAdd k)/(1+v (j.natAdd k))
  let W := ∑j,F j
  change 2≤W → (k:ℝ)*W≤10*(m:ℝ)*x v k
  intro large
  change 2≤W at large
  have wp : 0<W := by linarith
  have ent (j : Fin m) : F j≤1 := (div_le_one (by linarith only [vp (j.natAdd k)])).mpr (by linarith)
  have full : W≤m := by simpa [W] using sum_le_sum (s:=univ) (fun j _ => ent j)
  let q := ⌊W/2⌋₊
  have q0 : (q:ℝ)≤W/2 := Nat.floor_le (by positivity)
  have q1 : W/2<q+1 := Nat.lt_floor_add_one _
  have qm : q<m := by exact_mod_cast (show (q:ℝ)<m by linarith)
  let idx : Fin (k+m) := ⟨k+q,by omega⟩
  let b := v idx
  have bp : 0<b := vp _
  have tail (j : Fin m) : F j≤(if j.val<q then 1 else b) := by
    split_ifs with h
    · exact ent j
    · have atmost : v (j.natAdd k)≤b := hs (show idx≤j.natAdd k by change k+q≤k+j.val; omega)
      exact (div_le_self (vp _).le (by linarith only [vp (j.natAdd k)])).trans atmost
  have cq : ((univ : Finset (Fin m)).filter (fun j => j.val<q)).card=q := by
    let f : Fin q ↪ Fin m := Fin.castLEEmb qm.le
    have eq : univ.filter (fun j : Fin m => j.val<q)=univ.map f := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_map]
      constructor
      · intro h
        exact ⟨⟨j.val,h⟩,Fin.ext rfl⟩
      · rintro ⟨i,eq⟩
        rw [←eq]
        exact i.isLt
    simp [eq]
  have half : W/2≤(m:ℝ)*b := by
    have up := sum_le_sum (s:=univ) (fun j _ => tail j)
    rw [sum_ite] at up
    simp only [sum_const,nsmul_eq_mul,mul_one,cq] at up
    have ct : ((univ.filter (fun j : Fin m => ¬j.val<q)).card:ℝ)≤m := by exact_mod_cast ((card_le_univ _).trans_eq (Fintype.card_fin m))
    change W≤_ at up
    linarith only [up,q0,mul_le_mul_of_nonneg_right ct bp.le]
  let d := q+1
  let e := (@finSumFinEquiv (k+d) (m-d)).trans (finCongr (by omega : (k+d)+(m-d)=k+m))
  have lower := harmonic_core_count (d:=d) (by omega : k+m=(k+d)+(m-d)) (by omega) e v vp
  have head (i : Fin k) : (v (i.castAdd m))⁻¹≤(1+b⁻¹)*(1/(1+v (i.castAdd m))) := by
    have p := vp (i.castAdd m)
    have bnd : b≤v (i.castAdd m) := hs (show i.castAdd m ≤ idx by change i.val≤k+q; have := i.isLt; omega)
    have inv := inv_anti₀ bp bnd
    apply (le_of_mul_le_mul_right (a:=1+v (i.castAdd m)) _ (by linarith))
    rw [mul_assoc,div_mul_cancel₀ _ (by linarith),mul_one,mul_add,inv_mul_cancel₀ p.ne',mul_one]
    linarith
  have ht (i : Fin d) : (v (e (.inl (i.natAdd k))))⁻¹≤b⁻¹ := by
    apply inv_anti₀ bp
    apply hs
    change k+i.val≤k+q
    have := i.isLt
    dsimp only [d] at this
    omega
  have hheads := sum_le_sum (s:=univ) (fun i _ => head i)
  rw [←mul_sum] at hheads
  have caps := normalized_exclusion_budget hk hm v vp norm
  change _≤W at caps
  have sums : (∑i : Fin (k+d),(v (e (.inl i)))⁻¹)≤5*m := by
    rw [Fin.sum_univ_add]
    have he := hheads.trans (mul_le_mul_of_nonneg_left caps (by positivity))
    have htail := sum_le_sum (s:=univ) (fun i _ => ht i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at htail
    have ident (i : Fin k) : e (.inl (i.castAdd d))=i.castAdd m := Fin.ext rfl
    simp only [ident]
    have dw : (d:ℝ)≤W := by dsimp only [d]; push_cast; linarith
    have wh : W*b⁻¹≤2*m := by
      rw [←div_eq_mul_inv,div_le_iff₀ bp]
      linarith only [half]
    have dinv := mul_le_mul_of_nonneg_right dw (inv_pos.mpr bp).le
    nlinarith only [he,htail,dinv,wh,full]
  have x0 : 0≤x v k := universal_x_nonnegative (by omega : k≤k+m) v vp
  have kw := mul_le_mul_of_nonneg_left (show W≤2*(d:ℝ) by dsimp only [d]; push_cast; linarith only [q1]) (Nat.cast_nonneg k)
  have ll := lower.trans (mul_le_mul_of_nonneg_left sums x0)
  push_cast at ll
  nlinarith only [kw,ll,mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) (Nat.cast_nonneg d)]

#print axioms harmonic_tail_weight_bound
end VolumePaper.MultiEnd

