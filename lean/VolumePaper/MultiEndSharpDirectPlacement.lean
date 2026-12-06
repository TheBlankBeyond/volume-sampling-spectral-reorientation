import VolumePaper.MultiEndGaussianSharpFrame
import VolumePaper.MultiEndRobustPlacement

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- The Gaussian frame gives a uniform explicit floor whenever at most l
exceptional groups and l surplus measurements can occur. -/
theorem sharp_frame_floor {t h : ℕ} (ht : 6400≤t) (hp : 0<h) (size : 3*Real.sqrt t≤h) :
    ∃U : RMat (4*t) t,Parseval U ∧ ∀l : ℕ,RobustFrameFloor U l
      (((9/10:ℝ)*t)*((t-l-h:ℕ)/((7/2:ℝ)*(l+h:ℕ)))) := by
  obtain ⟨U,pu,protect⟩ := sharp_robust_physical_frame ht hp size
  refine ⟨U,pu,?_⟩
  intro l p ne nd
  obtain ⟨V,pv,null,pd,low⟩ := protect p
  refine ⟨V,pv,null,pd,le_trans ?_ low⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have kp := p.property.2.1
  have fit := p.property.2.2
  apply (div_le_div_of_nonneg_right (show ((t-l-h:ℕ):ℝ)≤(t-p.val.1.card-h:ℕ) by exact_mod_cast (by omega : t-l-h≤t-p.val.1.card-h)) (by positivity : (0:ℝ)≤7/2*(l+h:ℕ))).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast (by omega : p.val.2.card-(t-p.val.1.card)+h≤l+h)

/-- The rough nested Gaussian estimate placed in the actual prescribed
spectrum. The orientation and Gaussian frame are both produced, and every
physical size-k subset is covered. -/
theorem sharp_direct_pile_floor {n k t p u l h : ℕ} (ht : 6400≤t) (kh : 0<h) (size : 3*Real.sqrt t≤h)
    (kn : k≤n) (kl : k≤p+t+l) (lt : l≤t) (w : Fin n→ℝ) (wp : ∀j,0<w j)
    (d : Fin (4*t)→ℕ) (f : NoiseAxes (4*t) d ⊕ (Fin p ⊕ Fin u) ≃ Fin n)
    (idx : Fin t ↪ Fin (4*t)) {L η : ℝ} (lp : 0<L) (np : 0<η)
    (prior : ∀j,L≤w (f (.inl (.inl (idx j))))) (reserve : ∀j,L≤w (f (.inr (.inl j))))
    (mass : ∀i,η≤∑a,w (f (.inl (.inr ⟨i,a⟩)))) :
    let Z := ((9/10:ℝ)*t)*((t-l-h:ℕ)/((7/2:ℝ)*(l+h:ℕ)))
    min L (η*Z/(1+η*Z/L))≤x w k := by
  obtain ⟨U,pu,frame⟩ := sharp_frame_floor ht kh size
  exact robust_direct_placement (by omega) kn kl lt w wp d f idx U pu lp np (by positivity)
    (frame l) prior reserve mass

#print axioms sharp_direct_pile_floor
end VolumePaper.MultiEnd
