import VolumePaper.FixedEndDirectTrial
import VolumePaper.ExpansionPairs

namespace VolumePaper.FixedEnd
open Filter Finset VolumePaper.Model
open scoped Topology
noncomputable section

/-- The volume mean in reciprocal coordinates for arbitrary omission count. -/
theorem inverse_volume_mean {n l : ℕ} (hl : 0<l) (hln : l≤n)
    (w : Fin n → ℝ) (hw : ∀ i,0<w i) :
    y (fun i => (w i)⁻¹) (n-l) =
      ((n-l:ℕ)+1:ℝ)*elementary w (l-1)/elementary w l := by
  have coeff : elementary w l≠0 := (universal_elementary_positive hln w hw).ne'
  have prod : (∏ i,w i)≠0 := prod_ne_zero_iff.mpr (fun i _ => (hw i).ne')
  rw [y,elementary_reciprocal (by omega) w (fun i => (hw i).ne'),
    elementary_reciprocal (by omega) w (fun i => (hw i).ne'),
    show n-(n-l+1)=l-1 by omega,show n-(n-l)=l by omega]
  field_simp

/-- This is the exact scalar that multiplies the inverse-frame loss
after dividing that loss by the number of physical rows. -/
theorem inverse_rho_from_mean {n l : ℕ} (hl : 0<l) (hln : l≤n)
    (w : Fin n → ℝ) (hw : ∀ i,0<w i) :
    rho (fun i => (w i)⁻¹) (n-l) =
       (x (fun i => (w i)⁻¹) (n-l)/(n:ℝ))*
       ((n:ℝ)*elementary w l/(((n-l:ℕ)+1:ℝ)*elementary w (l-1))) := by
  have N : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have E : elementary w l≠0 := (universal_elementary_positive hln w hw).ne'
  have F : elementary w (l-1)≠0 := (universal_elementary_positive (by omega) w hw).ne'
  have D : ((n-l:ℕ)+1:ℝ)≠0 := by positivity
  rw [rho,inverse_volume_mean hl hln w hw]
  field_simp [N,E,F,D]
  <;> ring

#print axioms inverse_rho_from_mean

end
end VolumePaper.FixedEnd
