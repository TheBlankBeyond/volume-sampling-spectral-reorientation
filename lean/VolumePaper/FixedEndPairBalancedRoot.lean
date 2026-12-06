import VolumePaper.FixedEndPairBalancedLayout

namespace VolumePaper.FixedEnd.PairLocal
open VolumePaper.PairEnd
noncomputable section

theorem occupancy_root_scale_down {u v s : ℝ} (up : 0<u) (vp : 0<v) (sp : 0<s) :
    occupancyRoot (u/s) (v/s)=occupancyRoot u v/s := by
  unfold occupancyRoot
  rw [show (v/s)^2+8*(u/s)*(v/s)=(v^2+8*u*v)/s^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq sp.le]
  ring

theorem occupancy_root_equal {u : ℝ} (up : 0<u) : occupancyRoot u u=u := by
  unfold occupancyRoot
  rw [show u^2+8*u*u=(3*u)^2 by ring,Real.sqrt_sq (by positivity)]
  ring

theorem balanced_root_normalization (m : ℕ) :
    let n : ℕ := m+3
    let ξ := occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))
    normalizedPrefix m=ξ*((n:ℝ)/(m+1:ℝ)) := by
  let n := m+3
  let p := singletonCount n
  let h := doubleCount n
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  have mp : 0<(m:ℝ)+1 := by positivity
  obtain ⟨cp,ch,_,_,_,_,_⟩ := balanced_counts n (by dsimp [n]; omega)
  change normalizedPrefix m=occupancyRoot ((h:ℝ)/(n:ℝ)) ((p:ℝ)/(n:ℝ))*((n:ℝ)/(m+1:ℝ))
  rw [occupancy_root_scale_down (by exact_mod_cast ch) (by exact_mod_cast cp) np]
  rw [show occupancyRoot (h:ℝ) (p:ℝ)/(n:ℝ)*((n:ℝ)/(m+1:ℝ))=
    occupancyRoot (h:ℝ) (p:ℝ)/(m+1:ℝ) by field_simp [np.ne']]
  let q : ℝ := (m/3:ℕ)+1
  have qp : 0<q := by dsimp [q]; positivity
  have nd : n/3=m/3+1 := by dsimp [n]; omega
  have nr : n%3=m%3 := by dsimp [n]; omega
  rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with mr|mr|mr
  · have eq : 3*q-2=(m:ℝ)+1 := by
      dsimp [q]
      have e : (3:ℝ)*(m/3:ℕ)=(m:ℝ) := by exact_mod_cast (show 3*(m/3)=m by omega)
      linarith only [e]
    have pe : (p:ℝ)=q := by simp [p,singletonCount,nd,nr,mr,q]
    have he : (h:ℝ)=q := by simp [h,doubleCount,nd,nr,mr,q]
    rw [pe,he,occupancy_root_equal qp]
    simp [normalizedPrefix,mr,q,eq]
  · have eq : 3*q-1=(m:ℝ)+1 := by
      dsimp [q]
      have e : (3:ℝ)*(m/3:ℕ)+1=(m:ℝ) := by exact_mod_cast (show 3*(m/3)+1=m by omega)
      linarith only [e]
    have pe : (p:ℝ)=q+1 := by simp [p,singletonCount,nd,nr,mr,q,Nat.cast_add]
    have he : (h:ℝ)=q := by simp [h,doubleCount,nd,nr,mr,q]
    rw [pe,he]
    simp [normalizedPrefix,mr,q,eq]
  · have eq : 3*q=(m:ℝ)+1 := by
      dsimp [q]
      have e : (3:ℝ)*(m/3:ℕ)+2=(m:ℝ) := by exact_mod_cast (show 3*(m/3)+2=m by omega)
      linarith only [e]
    have pe : (p:ℝ)=q := by simp [p,singletonCount,nd,nr,mr,q,show (2:ℕ)≠1 by decide]
    have he : (h:ℝ)=q+1 := by simp [h,doubleCount,nd,nr,mr,q,Nat.cast_add]
    rw [pe,he]
    simp [normalizedPrefix,mr,q,eq,show (2:ℕ)≠1 by decide]

#print axioms balanced_root_normalization
end
end VolumePaper.FixedEnd.PairLocal
