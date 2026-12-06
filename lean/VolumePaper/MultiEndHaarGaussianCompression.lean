import VolumePaper.MultiEndGaussianRotations
import VolumePaper.FrameExtension

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model

/-- Compressing the features of an independent Gaussian sample by any
fixed isometry produces the smaller standard Wishart array exactly. -/
theorem compress_gaussian_features {N r q : ℕ} (e : Fin q ↪ Fin r)
    (V : RMat r q) (pv : Parseval V) :
    MeasurePreserving (fun A : RMat N r=>A*V) (standardArray N r) (standardArray N q) := by
  obtain ⟨O,ort,cols⟩ := extend_parseval e V pv
  have rot : Orthogonal Oᵀ := by
    change (Oᵀ)ᵀ*Oᵀ=1
    rw [transpose_transpose]
    exact Matrix.mul_eq_one_comm.mp ort
  have right := gaussian_array_right (n:=N) rot
  simp only [transpose_transpose] at right
  have first := (transpose_standard_array N r).comp right
  have choose := (iid_restrict_labels (standardCoordinates N) e).comp first
  have total := (transpose_standard_array q N).comp choose
  convert total using 1
  funext A i j
  change (∑a,A i a*V a j)=∑a,A i a*O a (e j)
  simp only [cols]

#print axioms compress_gaussian_features
end VolumePaper.MultiEnd
