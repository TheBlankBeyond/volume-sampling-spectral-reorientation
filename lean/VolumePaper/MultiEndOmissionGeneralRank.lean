import VolumePaper.MultiEndPhysicalOmissionAspect

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- Rank-parametric version suited to applying a single L along a dimension sequence. -/
theorem prescribed_omission_rank_lower (N r L t k : ℕ) (room : L≤r) (lp : 0<L) (np : 0<N)
    (e : Fin r ↪ Fin N) (fit : r≤N) (kn : k≤r+t) (omitted : r+t-k≤r)
    (v : Fin (r+t)→ℝ) (vp : ∀j,0<v j) (w : Fin r→ℝ) (wp : ∀i,0<w i)
    (q : Fin N→ℕ) (qp : ∀i,0<q i) (popEquiv : (Σi,Fin (q i))≃Fin (r+t))
    {a c D₀ D u H M δ : ℝ} (ap : 0<a) (cn : 0≤c) (dp : 0<D₀) (more : D₀≤D)
    (up : 0<u) (hp : 0<H) (mp : 0<M) (del : 0<δ) (ds : δ<1)
    (strong : ∀i,w i≤v (i.castAdd t)) (weak : ∀i : Fin t,(v (i.natAdd r))⁻¹≤c)
    (pop : ∀i,a≤(N:ℝ)*q i) (noise : ∀i,c*((N:ℝ)*q i)≤D₀)
    (cap : ∀i,D*w i≤u) (wc : ∀i,w i≤M) (mass : 0<∑i,w i) (rank : (L:ℝ)*u⁻¹≤(δ/2)*H)
    (raw : haarFrame N r e (someHaarMinor (q:=r) u H)<1)
    (entropy : (2:ℝ≥0∞)^N*((r.choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    let m := r+t-k
    a*(((1-δ)*(∑i,w i)/r)*H+((m:ℝ)-r)/D)/(1+D₀/D)≤x v k
    := by
  obtain ⟨s,eq⟩ : ∃s,r=s+L := ⟨r-L,(Nat.sub_add_cancel room).symm⟩
  subst r
  exact prescribed_omission_haar_lower N s L t k lp np e fit kn omitted v vp w wp q qp popEquiv ap cn dp
    more up hp mp del ds strong weak pop noise cap wc mass rank raw entropy

#print axioms prescribed_omission_rank_lower
end VolumePaper.MultiEnd
