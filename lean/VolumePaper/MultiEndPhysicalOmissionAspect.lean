import VolumePaper.MultiEndOmissionGroups
import VolumePaper.MultiEndHaarWeightedOmissions

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- Bound on x of the original positive spectrum, including every
replication population and the two different prices for duplicate rows
and rank loss. Haar success and the elementary explicit entropy budget
are the only probabilistic premises. -/
theorem prescribed_omission_haar_lower (N s L t k : ℕ) (lp : 0<L) (np : 0<N)
    (e : Fin (s+L) ↪ Fin N) (fit : s+L≤N) (kn : k≤(s+L)+t) (omitted : (s+L)+t-k≤s+L)
    (v : Fin ((s+L)+t)→ℝ) (vp : ∀j,0<v j) (w : Fin (s+L)→ℝ) (wp : ∀i,0<w i)
    (q : Fin N→ℕ) (qp : ∀i,0<q i) (popEquiv : (Σi,Fin (q i))≃Fin ((s+L)+t))
    {a c D₀ D u H M δ : ℝ} (ap : 0<a) (cn : 0≤c) (dp : 0<D₀) (more : D₀≤D)
    (up : 0<u) (hp : 0<H) (mp : 0<M) (del : 0<δ) (ds : δ<1)
    (strong : ∀i,w i≤v (i.castAdd t)) (weak : ∀i : Fin t,(v (i.natAdd (s+L)))⁻¹≤c)
    (pop : ∀i,a≤(N:ℝ)*q i) (noise : ∀i,c*((N:ℝ)*q i)≤D₀)
    (cap : ∀i,D*w i≤u) (wc : ∀i,w i≤M) (mass : 0<∑i,w i) (rank : (L:ℝ)*u⁻¹≤(δ/2)*H)
    (raw : haarFrame N (s+L) e (someHaarMinor (q:=s+L) u H)<1)
    (entropy : (2:ℝ≥0∞)^N*(((s+L).choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    let r := s+L
    let m := r+t-k
    a*(((1-δ)*(∑i,w i)/r)*H+((m:ℝ)-r)/D)/(1+D₀/D)≤x v k := by
  let r := s+L
  let m := r+t-k
  let B := x v k/a
  let W := (1-δ)*(∑i,w i)/r
  have dpos := dp.trans_le more
  obtain ⟨U,pu,good⟩ := haar_weighted_omission_frame N s L lp np e fit w up hp mp del ds
    (fun i=>(wp i).le) wc mass rank raw entropy
  obtain ⟨j,jc,deficit,f,cost⟩ := grouped_omission_trace_budget np kn v vp U pu q qp popEquiv w wp
    ap cn dp more up strong weak pop noise cap
  have lo := good j f (jc.trans omitted)
  let X := sqrt (N:ℝ) • (U.submatrix f id)
  change W*H<weightedGram w (Xᵀ*X+u • 1)⁻¹ at lo
  change weightedGram w (Xᵀ*X+u • 1)⁻¹+((j:ℝ)-r)/D≤B at cost
  change (m:ℝ)-j≤D₀*B at deficit
  have lower : W*H+((m:ℝ)-r)/D≤(1+D₀/D)*B := by
    have price := div_le_div_of_nonneg_right deficit dpos.le
    calc
      W*H+((m:ℝ)-r)/D = (W*H+((j:ℝ)-r)/D)+((m:ℝ)-j)/D := by ring
      _ ≤ B+D₀*B/D := add_le_add ((add_le_add lo.le le_rfl).trans cost) price
      _ = (1+D₀/D)*B := by ring
  change a*(W*H+((m:ℝ)-r)/D)/(1+D₀/D)≤x v k
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg dp.le dpos.le))).mpr
  calc
    a*(W*H+((m:ℝ)-r)/D)≤a*((1+D₀/D)*B) := mul_le_mul_of_nonneg_left lower ap.le
    _=x v k*(1+D₀/D) := by dsimp [B]; field_simp

#print axioms prescribed_omission_haar_lower
end VolumePaper.MultiEnd
