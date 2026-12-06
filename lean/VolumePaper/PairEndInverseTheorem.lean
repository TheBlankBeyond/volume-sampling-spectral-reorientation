import VolumePaper.PairEndSequenceTerminal
import VolumePaper.PairEndNormalize
import VolumePaper.PairEndBounds

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

theorem original_inverse_rigidity {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (v : ∀j,Fin (k j+2) → ℝ) (hv : ∀j i,0<v j i) :
    Tendsto (fun j => rho (v j) (k j)) atTop (𝓝 (2/3)) ↔
      Tendsto (fun j => orderedInverse (v j) 0) atTop (𝓝 (1/2)) ∧
      Tendsto (fun j => orderedInverse (v j) 1) atTop (𝓝 (1/2)) := by
  have H j := ordered_inverse_representation (v j) (hv j)
  have h := inverse_rigidity_iff hk (fun j => orderedInverse (v j)) (fun j => (H j).1)
    (fun j => (H j).2.1) (fun j => (H j).2.2.1)
  simpa only [fun j => (H j).2.2.2] using h

private theorem infimum_eventual_floor (c : ℝ) (hc : c<2/3) :
    ∀ᶠ k : ℕ in atTop,c<C (k+2) k := by
  by_contra h
  have freq : ∃ᶠ k : ℕ in atTop,C (k+2) k≤c := by simpa only [Filter.Frequently,not_le] using h
  obtain ⟨k,hk,hC⟩ := subseq_forall_of_frequently (x:=id) (p:=fun k : ℕ => C (k+2) k≤c) tendsto_id freq
  change Tendsto k atTop atTop at hk
  let t := (c+2/3)/2
  have ht : c<t ∧ t<2/3 := by dsimp [t]; constructor <;> linarith only [hc]
  have pick (j : ℕ) : ∃v : Fin (k j+2) → ℝ,(∀i,0<v i) ∧ rho v (k j)<t := by
    let S : Set ℝ := {z | ∃v : Fin (k j+2) → ℝ,(∀i,0<v i) ∧ z=rho v (k j)}
    have ne : S.Nonempty := ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩
    obtain ⟨z,⟨v,hv,rfl⟩,hz⟩ := exists_lt_of_csInf_lt ne ((hC j).trans_lt ht.1)
    exact ⟨v,hv,hz⟩
  choose v hv hlim using pick
  let r (j : ℕ) : Set.Icc (0:ℝ) 1 := ⟨rho (v j) (k j),div_nonneg
    (universal_x_nonnegative (by omega) (v j) (hv j)) (universal_y_positive (by omega) (v j) (hv j)).le,
    (hlim j).le.trans (by linarith only [ht.2])⟩
  obtain ⟨L,φ,hφ,con⟩ := CompactSpace.tendsto_subseq r
  have hR : Tendsto (fun j => rho (v (φ j)) (k (φ j))) atTop (𝓝 (L:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp con
  have hL : (L:ℝ)≤t := le_of_tendsto_of_tendsto' hR tendsto_const_nhds (fun j => (hlim (φ j)).le)
  have H j := ordered_inverse_representation (v (φ j)) (hv (φ j))
  have hW : Tendsto (fun j => rho (fun i => (orderedInverse (v (φ j)) i)⁻¹) (k (φ j))) atTop (𝓝 (L:ℝ)) :=
    hR.congr (fun j => (H j).2.2.2.symm)
  have eq := (inverse_low_sequence_terminal (hk.comp hφ.tendsto_atTop)
    (fun j => orderedInverse (v (φ j))) (fun j => (H j).1) (fun j => (H j).2.1) (fun j => (H j).2.2.1)
    (hL.trans ht.2.le) hW).1
  linarith only [eq,hL,ht.2]

theorem inverse_pair_infimum_limit :
    Tendsto (fun n : ℕ => C n (n-2)) atTop (𝓝 (2/3)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  simp only [Nat.add_sub_cancel]
  apply tendsto_order.mpr
  refine ⟨fun c hc => infimum_eventual_floor c hc,?_⟩
  intro c hc
  have hg : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have H := (tendsto_const_nhds (x:=(2/3:ℝ))).add ((tendsto_const_nhds (x:=(2/3:ℝ))).div_atTop hg)
  rw [add_zero] at H
  filter_upwards [eventually_ge_atTop 2,(tendsto_order.1 H).2 c hc] with k hk h
  have HH := (finite_upper (show 4≤k+2 by omega)).2
  rw [Nat.add_sub_cancel] at HH
  apply HH.trans_lt
  have eq : 2*((k+2:ℕ):ℝ)/(3*(((k+2:ℕ):ℝ)-1))=2/3+(2/3)/((k:ℝ)+1) := by
    push_cast
    have hz : 0<(k:ℝ)+2-1 := by linarith only [show 0≤(k:ℝ) by positivity]
    field_simp
    ring
  exact eq.trans_lt h

/-- The complete unrestricted inverse pair comparisons of Theorem 5.3. -/
theorem unrestricted_inverse_pair_comparisons :
    Tendsto (fun n : ℕ => C n (n-2)) atTop (𝓝 (2/3)) ∧
      ∀ (k : ℕ → ℕ),Tendsto k atTop atTop → ∀v : (j : ℕ) → Fin (k j+2) → ℝ,
      (∀j i,0<v j i) →
      (Tendsto (fun j => rho (v j) (k j)) atTop (𝓝 (2/3)) ↔
        Tendsto (fun j => orderedInverse (v j) 0) atTop (𝓝 (1/2)) ∧
        Tendsto (fun j => orderedInverse (v j) 1) atTop (𝓝 (1/2))) :=
  ⟨inverse_pair_infimum_limit,fun _ h => original_inverse_rigidity h⟩

end VolumePaper.PairEnd
