import VolumePaper.FixedMatchedInfima
import VolumePaper.PairSharpFull

namespace VolumePaper.Design
open Filter Set VolumePaper.Model
open scoped Topology

theorem beta_two : beta 2 = 4/3 := by
  let m (n : ℕ) := 3*(n+2)
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [m]; omega) tendsto_id
  have he (n : ℕ) : B (m n) 2 / (m n:ℝ) = 4/3 := by
    let N := m n
    have hN : 4≤N := by dsimp [N,m]; omega
    let e : Fin 2 ↪ Fin N := Fin.castLEEmb (by omega)
    have hex (t : ℝ) (ht : 0<t) :
        ProjectorLimit.ridgeSup N 2 t = PairSharp.F N t := by
      have H := (PairSharp.pair_laws hN e ht).omit_sharp.mpr
        (show 3∣N from ⟨n+2,rfl⟩)
      rw [matched_numerator e (by omega) ht] at H
      rw [← H]
      unfold ProjectorLimit.ridgeSup ridgeMaximum
      congr 1
      ext z
      simp [ridgeMinimum, ProjectorLimit.ridgeMinimum, ProjectorLimit.costSet,
        ridgeCost, ProjectorLimit.ridgeCost]
    have hB := ProjectorLimit.ridgeSup_tendsto (n := N) (d := 2) (by omega)
    have hF : Tendsto (PairSharp.F N) (𝓝[>] 0) (𝓝 (4*(N:ℝ)/3)) := by
      have hc : ContinuousAt (PairSharp.F N) 0 := by
        unfold PairSharp.F
        fun_prop (disch := norm_num)
      simpa [PairSharp.F] using
        (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto (s := Ioi (0:ℝ)))
    have H := hF.congr' (f₂ := ProjectorLimit.ridgeSup N 2) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hex t ht).symm)
    change B N 2 / (N:ℝ) = _
    rw [tendsto_nhds_unique hB H]
    have hp : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
    field_simp [hp.ne']
  have h1 := (scaled_basis_tendsto 2).comp hm
  have h2 : Tendsto (fun n => B (m n) 2/(m n:ℝ)) atTop (𝓝 (4/3:ℝ)) := by
    exact tendsto_const_nhds.congr (fun n => (he n).symm)
  exact tendsto_nhds_unique h1 h2

end VolumePaper.Design
