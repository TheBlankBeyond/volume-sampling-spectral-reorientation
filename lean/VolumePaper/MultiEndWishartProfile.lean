import VolumePaper.MultiEndWishartChernoff
import VolumePaper.MultiEndWishartWindow
import VolumePaper.MultiEndWishartWindowAssembly
import VolumePaper.MultiEndWishartProfileCosts

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {β : Type*} [Fintype β] [DecidableEq β]

theorem gaussian_disjoint_profile_chernoff {r s : ℕ} (owner : Fin r→Option β) (A : β→Finset (Fin r))
    (a b L P : β→ℕ) (q δ : β→ℝ) (h t : ℝ) (tn : 0≤t)
    (fit : ∀c,a c<r ∧ b c<r) (starts : ∀c i,i∈A c→a c ≤ i.val ∧ i.val+L c≤b c)
    (belongs : ∀c i,i∈A c → owner i=some c)
    (cover : ∀c i,i∈A c→∀k,i≤k→k.val < i.val+L c → owner k=some c)
    (upper : ∀k c,owner k=some c→k.val<b c)
    (geo : ∀c,0<q c ∧ q c<1) (delta : ∀c,0≤δ c ∧ δ c≤1)
    (small : ∀c,L c*((s:ℝ)/((r:ℝ)-b c))≤δ c)
    (integer : ∀c,t*((1/((r:ℝ)-b c))/(1-q c)^2)≤P c)
    (room : ∀c,2*(P c:ℝ)<(r:ℝ)-b c) :
    standardArray (s+r) r (smallRawTrace (s+r) r h)≤ENNReal.ofReal (exp
      (t*(h-∑c,(A c).card*((1-δ c)/((r:ℝ)+s-a c))*
          (∑j∈range (L c),(q c)^j*(1+(1-q c)*j)))+
       ∑k : Fin r,(owner k).elim 0 (fun c=>2*(P c:ℝ)*(P c+1)/((r:ℝ)-b c-2*P c)))) := by
  classical
  let wc (c : Option β) : Fin r→Fin r→ℝ := c.elim 0 (fun v=>geometricWindow s (A v) (L v) (q v))
  let w (i j : Fin r) := wc (owner i) i j
  let p (k : Fin r) := (owner k).elim 0 P
  have wn (i j : Fin r) : 0≤w i j := by
    cases z : owner i with
    | none => simp [w,wc,z]
    | some c => simpa [w,wc,z] using geometric_window_nonnegative s (A c) (L c) (geo c).1.le i j
  have off (c : Option β) (i j : Fin r) (ne : c≠owner i) : wc c i j=0 := by
    cases c with
    | none => rfl
    | some c =>
      have no : i∉A c := fun hi=>ne (belongs c i hi).symm
      simp [wc,geometricWindow,no]
  have baseline := disjoint_window_tangent owner wc off (chiNominal s r) (offNominal r)
  rw [Fintype.sum_option] at baseline
  have zero : wishartTraceTangent (wc none) (chiNominal s r) (offNominal r)=0 := by
    simp [wishartTraceTangent,wc]
  rw [zero,zero_add] at baseline
  have base : (∑c,(A c).card*((1-δ c)/((r:ℝ)+s-a c))*
      (∑j∈range (L c),(q c)^j*(1+(1-q c)*j))) ≤wishartTraceTangent w (chiNominal s r) (offNominal r) := by
    rw [show wishartTraceTangent w (chiNominal s r) (offNominal r)=_ from baseline]
    exact sum_le_sum (fun c _=>geometric_window_tangent_floor (A c) (starts c) (fit c).2 (delta c).1 (delta c).2
      (geo c).1 (geo c).2 (small c) (fit c).1)
  have live (i k j : Fin r) (ik : i≤k) (kj : k≤j) (nz : w i j≠0) :
      ∃c,owner i=some c ∧ owner k=some c ∧ w i j=1/((r:ℝ)+s-i.val)*(q c)^(j.val-i.val) := by
    cases eq : owner i with
    | none => simp [w,wc,eq] at nz
    | some c =>
      by_cases v : i∈A c ∧ i≤j ∧ j.val < i.val+L c
      · exact ⟨c,rfl,cover c i v.1 k ik (by omega),by simp [w,wc,eq,geometricWindow,v]⟩
      · simp [w,wc,eq,geometricWindow,v] at nz
  have flux (k : Fin r) : t*chiDiagonalFlux w k≤p k ∧ t*chiSuperFlux w k≤p k := by
    cases z : owner k with
    | none =>
      have vanish (i j : Fin r) (ik : i≤k) (kj : k≤j) : w i j=0 := by
        by_contra nz
        obtain ⟨c,_,bad,_⟩ := live i k j ik kj nz
        simp [z] at bad
      have dc : chiDiagonalFlux w k=0 := by
        apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
        split_ifs with v
        · exact vanish i j v.1 v.2
        · rfl
      have sc : chiSuperFlux w k=0 := by
        apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
        split_ifs with v
        · exact vanish i j v.1 v.2.le
        · rfl
      simp [dc,sc,p,z]
    | some c =>
      have den : 0<(r:ℝ)-b c := sub_pos.mpr (by exact_mod_cast (fit c).2)
      have cap (i j : Fin r) (ik : i≤k) (kj : k≤j) : w i j≤(1/((r:ℝ)-b c))*(q c)^(j.val-i.val) := by
        by_cases nz : w i j=0
        · rw [nz]; exact mul_nonneg (by positivity) (pow_nonneg (geo c).1.le _)
        obtain ⟨v,_,ev,eq⟩ := live i k j ik kj nz
        have ec : v=c := Option.some.inj (ev.symm.trans z)
        subst v
        rw [eq]
        have low : (i.val:ℝ)≤b c := by exact_mod_cast (show i.val≤b c by have := upper k c z; omega)
        have sn := Nat.cast_nonneg (α:=ℝ) s
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le den (by linarith only [low,sn])) (pow_nonneg (geo c).1.le _)
      have bounds := chi_geometric_flux_bound w k wn (b:=1/((r:ℝ)-b c)) (by positivity) (geo c).1.le (geo c).2 cap
      have dc := (mul_le_mul_of_nonneg_left bounds.2 tn).trans (integer c)
      simpa [p,z] using And.intro dc ((mul_le_mul_of_nonneg_left bounds.1 tn).trans dc)
  have enough (i : Fin r) (ne : p i≠0) : 2*(p i:ℝ)<offDF r i.val := by
    cases z : owner i with
    | none => simp [p,z] at ne
    | some c =>
      have bounds := window_degree_floor (s:=s) (upper i c z) (fit c).2.le
      simpa [p,z,offDF] using (room c).trans_le bounds.2
  apply (gaussian_inverse_trace_chernoff s r w wn h t tn p p (fun i=>(flux i).1) (fun i=>(flux i).2) enough).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left base h) tn)
  apply sum_le_sum
  intro k _
  cases z : owner k with
  | none => simp [p,z,positiveChiCost,negativeChiCost]
  | some c =>
    have bounds := window_degree_floor (s:=s) (upper k c z) (fit c).2.le
    simpa [p,z,chiDF,offDF] using paired_chi_cost_cap bounds.1 bounds.2 (room c)

#print axioms gaussian_disjoint_profile_chernoff
end VolumePaper.MultiEnd

