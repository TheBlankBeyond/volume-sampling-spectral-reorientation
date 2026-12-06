import VolumePaper.MultiEndFlatClippedBudget
import VolumePaper.MultiEndHaarWeightedOmissions
import VolumePaper.MultiEndSharpOmissionScaling

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem haar_weighted_omission_rank {N r L : ℕ} (lp : 0<L) (lr : L≤r) (np : 0<N)
    (e : Fin r ↪ Fin N) (fit : r≤N) (w : Fin r→ℝ)
    {u H M δ : ℝ} (up : 0<u) (hp : 0<H) (mp : 0<M) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤M) (mass : 0<∑i,w i)
    (rank : (L:ℝ)*u⁻¹≤(δ/2)*H)
    (raw : haarFrame N r e (someHaarMinor (q:=r) u H)<1)
    (entropy : (2:ℝ≥0∞)^N*((r.choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    ∃V : RMat N r,Parseval V ∧ ∀(j : ℕ) (f : Fin j ↪ Fin N),j≤r →
      let X := sqrt (N:ℝ) • (V.submatrix f id)
      ((1-δ)*(∑i,w i)/r)*H < weightedGram w (Xᵀ*X+u • 1)⁻¹ := by
  obtain ⟨s,eq⟩ : ∃s,r=s+L := ⟨r-L,(Nat.sub_add_cancel lr).symm⟩
  subst r
  exact haar_weighted_omission_frame N s L lp np e fit w up hp mp dp ds wn wc mass rank raw entropy

/-- Aspect-uniform physical omission bound on the original arbitrary
spectrum. The weak cost depends on total inverse mass and maximum individual
inverse weight together with N, irrespective of the number of copies. -/
theorem original_flat_omission_bound (k m N L : ℕ) (hm : 0<m) (np : 0<N)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (norm : elementary v (k+1)=elementary v k)
    (P : Finset (Fin (k+m))) (room : L≤P.card) (lp : 0<L) (fit : P.card≤N)
    (popfit : N<k+m) (omitfit : m≤P.card)
    (e : Fin P.card ↪ Fin N) {a c D₀ D u h M δ S Sw : ℝ} (ap : 0<a) (cn : 0≤c)
    (dp : 0<D₀) (more : D₀≤D) (up : 0<u) (hp : 0<h) (mp : 0<M) (del : 0<δ) (ds : δ<1)
    (sp : 0<S) (weak : ∀i∉P,(v i)⁻¹≤c) (weakmass : (∑i∈Pᶜ,(v i)⁻¹)≤Sw)
    (pop : a≤(N:ℝ)*(((k+m-N)/N+1:ℕ):ℝ)) (noise : (N:ℝ)*c+2*(Sw+N*c)≤D₀)
    (cap : D*M≤u)
    (mass : 0<∑i∈P,min (v i) M) (rank : (L:ℝ)*u⁻¹≤(δ/2)*(h*sqrt P.card))
    (raw : haarFrame N P.card e (someHaarMinor (q:=P.card) u (h*sqrt P.card))<1)
    (entropy : (2:ℝ≥0∞)^N*((P.card.choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i∈P,min (v i) M))))<ENNReal.ofReal (δ/4)) :
    (a/((k:ℝ)+1))/(1+2*D₀/D)*
      (((1-δ)*((∑i∈P,min (v i) M)/S)*h)*(sqrt (m:ℝ)/sqrt P.card)-
        sqrt (m:ℝ)*((P.card:ℝ)-m)/(D*S))≤sqrt (m:ℝ)*rho v k/S := by
  classical
  let w (i : Fin P.card) := min (v (P.equivFin.symm i).val) M
  have wp i : 0<w i := lt_min (vp _) mp
  have lim i : w i≤M := min_le_right _ _
  have eq : (∑i,w i)=∑i∈P,min (v i) M := (Equiv.sum_comp P.equivFin.symm
    (fun i : P=>min (v i.val) M)).trans (Finset.sum_coe_sort P (fun i=>min (v i) M))
  have rp : 0<(P.card:ℝ) := by exact_mod_cast lp.trans_le room
  let H := h*sqrt P.card
  obtain ⟨U,pu,good⟩ := haar_weighted_omission_rank lp room np e fit w up (mul_pos hp (sqrt_pos.mpr rp))
    mp del ds (fun i=>(wp i).le) lim (eq.symm ▸ mass) rank raw (eq.symm ▸ entropy)
  have Dp := dp.trans_le more
  obtain ⟨j,jc,debit,f,score⟩ := flat_clipped_budget np popfit (by omega : k≤k+m) v vp P fit U pu w wp
    (fun i=>min_le_left _ _) ap cn dp more up weak weakmass pop noise
    (fun i=>(mul_le_mul_of_nonneg_left (lim i) Dp.le).trans cap)
  have sz : k+m-k=m := by omega
  rw [sz] at jc debit
  have lo := good j f (jc.trans omitfit)
  let X := sqrt (N:ℝ) • U.submatrix f id
  let B := x v k/a
  let W := (1-δ)*(∑i,w i)/P.card
  change W*H<weightedGram w (Xᵀ*X+u • 1)⁻¹ at lo
  change weightedGram w (Xᵀ*X+u • 1)⁻¹+((j:ℝ)-P.card)/D≤B at score
  have physical : a*(W*H+((m:ℝ)-P.card)/D)/(1+2*D₀/D)≤x v k := by
    have pay := div_le_div_of_nonneg_right debit Dp.le
    have lower : W*H+((m:ℝ)-P.card)/D≤(1+2*D₀/D)*B := by
      calc _ = (W*H+((j:ℝ)-P.card)/D)+((m:ℝ)-j)/D := by ring
           _ ≤ B+2*D₀*B/D := add_le_add ((add_le_add lo.le le_rfl).trans score) pay
           _ = _ := by ring
    apply (div_le_iff₀ (by positivity : 0<1+2*D₀/D)).mpr
    calc _ ≤ a*((1+2*D₀/D)*B) := mul_le_mul_of_nonneg_left lower ap.le
         _ = _ := by dsimp [B]; field_simp
  dsimp only [W,H] at physical
  rw [eq] at physical
  exact sharp_omission_scaling v vp hm norm Dp (by positivity) sp rp physical

#print axioms original_flat_omission_bound
end VolumePaper.MultiEnd
