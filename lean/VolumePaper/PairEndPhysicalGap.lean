import VolumePaper.PairEndPhysicalGain

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped Topology BigOperators

private theorem finite_strict_margin {l : ℕ} (M N : Fin l → Fin l → ℝ) {q E : ℝ} (hE : 0<E)
    (h : ∀i j,q*M i j<E*N i j) :
    ∃ K : ℝ,q<K*E ∧ ∀i j,K*M i j<N i j := by
  have h₀ (i j) : q/E*M i j<N i j := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hE]
    simpa [mul_comm (N i j) E] using h i j
  have H : ∀ᶠ z : ℝ in 𝓝 (q/E),∀i j,z*M i j<N i j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact ((continuousAt_id (x:=q/E)).mul_const (M i j)).eventually_lt
      (tendsto_const_nhds (x:=N i j)) (h₀ i j)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp H
  let K := q/E+ε/2
  have hd : dist K (q/E)<ε := by simp [K,abs_of_pos hε]; linarith
  refine ⟨K,?_,hball hd⟩
  have H' : q/E<K := by dsimp [K]; linarith
  exact (div_lt_iff₀ hE).mp H'

/-- A strict finite-row spectral core implies a fixed positive physical
gap above the target for arbitrary positive tails with vanishing total mass. -/
theorem concentrated_physical_gap {d l : ℕ} (hg : 0<l)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,d<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (a : Fin d → ℝ) (has : ∑i,a i=1)
    (hal : ∀i,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (a i)))
    (U : RMat l d) (hU : Parseval U) (p : Fin l → ℝ) (hp : ∀i,0<p i) (hps : ∑i,p i=1)
    (q : ℝ) (hE : 0<(1-∑i,(a i)^2)/2) (slack :
      let C := U*diagonal a*Uᵀ
      let E := (1-∑i,(a i)^2)/2
      ∀i j,q*(C i i*C j j-C i j*C j i)<E*(C i i*p j+C j j*p i)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ j in atTop, q+δ<rho (fun i => (w j i)⁻¹) (k j) := by
  let C := U*diagonal a*Uᵀ
  let E := (1-∑i,(a i)^2)/2
  obtain ⟨K,hK,hslack⟩ := finite_strict_margin
    (fun i j => C i i*C j j-C i j*C j i) (fun i j => C i i*p j+C j j*p i) hE slack
  change q<K*E at hK
  refine ⟨(K*E-q)/2,by linarith only [hK],?_⟩
  apply concentrated_rho_floor hg k hk hd w hw hs ord a has hal U hU p hp hps K hslack
  change q+(K*E-q)/2<K*E
  linarith only [hK]

end VolumePaper.PairEnd

