import VolumePaper.UniversalEqualization
import VolumePaper.SchurResidualFidelity
import VolumePaper.PairTailSpectralData
import VolumePaper.MeanLimit

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

/-- An equalizing orientation attains the maximin once every orientation admits
a subset at or below the common residual. -/
theorem x_of_equalizing_orientation {n k : ℕ} (ev : Fin n → ℝ) (a : ℝ)
    (hupper : ∀ O : Square n, Orthogonal O →
      ∃ I : Finset (Fin n), I.card = k ∧ residual (orientation ev O) I ≤ a)
    (hequal : ∃ O : Square n, Orthogonal O ∧
      ∀ I : Finset (Fin n), I.card = k → residual (orientation ev O) I = a) :
    x ev k = a := by
  classical
  let costs (O : Square n) := {v | ∃ I : Finset (Fin n), I.card=k ∧
    v=residual (orientation ev O) I}
  let S := {r | ∃ O : Square n, Orthogonal O ∧ r=sInf (costs O)}
  have hub : ∀ r ∈ S, r ≤ a := by
    rintro _ ⟨O,ho,rfl⟩
    obtain ⟨I,hi,hle⟩ := hupper O ho
    have hf : (costs O).Finite :=
      (Set.finite_range (residual (orientation ev O))).subset (by
        rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
    exact (csInf_le hf.bddBelow (show residual (orientation ev O) I ∈ costs O
      from ⟨I,hi,rfl⟩)).trans hle
  obtain ⟨O,ho,he⟩ := hequal
  obtain ⟨I,hi,_⟩ := hupper O ho
  have hc : costs O = {a} := by
    ext v; constructor
    · rintro ⟨J,hj,rfl⟩; exact he J hj
    · rintro rfl; exact ⟨I,hi,(he I hi).symm⟩
  have ha : a ∈ S := ⟨O,ho,by rw [hc,csInf_singleton]⟩
  exact le_antisymm (csSup_le ⟨a,ha⟩ hub) (le_csSup ⟨a,hub⟩ ha)

theorem universal_trace_orientation {n : ℕ} (ev : Fin n → ℝ) (O : Square n)
    (ho : Orthogonal O) : (orientation ev O).trace = ∑ i, ev i := by
  rw [orientation,Matrix.trace_mul_cycle,show O.transpose*O=1 from ho,Matrix.one_mul,trace_diagonal]

theorem universal_elementary_one {n : ℕ} (ev : Fin n → ℝ) :
    elementary ev 1 = ∑ i, ev i := by
  simp [elementary,powersetCard_one]

private theorem elementary_top {n : ℕ} (ev : Fin n → ℝ) :
    elementary ev n = ∏ i, ev i := by
  have h : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [elementary,h]

theorem universal_complement_singleton {n : ℕ} (K : Square n) (i : Fin n) :
    residual K ({i} : Finset (Fin n))ᶜ = (K⁻¹ i i)⁻¹ := by
  classical
  let J : Finset (Fin n) := {i}
  let p : J := ⟨i,by simp [J]⟩
  have hval (q : J) : q.val = i := Finset.mem_singleton.mp q.property
  letI : Unique J := ⟨⟨p⟩,fun q => Subtype.ext (hval q)⟩
  have he : principal K⁻¹ J = diagonal (fun _ : J => K⁻¹ i i) := by
    ext r q
    rw [Subsingleton.elim r q, diagonal_apply_eq]
    simp [principal,hval]
  refine (congrArg (fun S : Finset (Fin n) => (principal K⁻¹ S)⁻¹.trace) (compl_compl J)).trans ?_
  change (principal K⁻¹ J)⁻¹.trace = _
  rw [Matrix.inv_subsingleton,trace_diagonal]
  simp [principal,hval,Ring.inverse_eq_inv]

theorem universal_y_codimension_one {n : ℕ} (hn : 1 ≤ n) (ev : Fin n → ℝ)
    (he : ∀ i, 0 < ev i) :
    y ev (n-1) = ((∑ i, (ev i)⁻¹) / n)⁻¹ := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : (∏ i, ev i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (he i).ne'
  have hs : 0 < ∑ i, (ev i)⁻¹ := sum_pos (fun i _ => inv_pos.mpr (he i)) univ_nonempty
  have e := elementary_reciprocal (k:=1) hn ev (fun i => (he i).ne')
  rw [universal_elementary_one] at e
  have hden : elementary ev (n-1) = (∑ i, (ev i)⁻¹) * ∏ i, ev i :=
    (eq_div_iff hp).mp e |>.symm
  rw [y,show n-1+1=n by omega,elementary_top,hden,Nat.cast_sub hn]
  push_cast
  field_simp <;> ring

/-- Endpoint ratio for omission of one coordinate on an arbitrary strictly
positive real spectrum, in the physical maximin model. -/
theorem universal_codimension_one {n : ℕ} (hn : 2 ≤ n) (ev : Fin n → ℝ)
    (he : ∀ i, 0 < ev i) : rho ev (n-1) = 1 := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let a := (∑ i, (ev i)⁻¹) / n
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha : 0<a := div_pos (sum_pos (fun i _ => inv_pos.mpr (he i)) univ_nonempty) hn'
  have hs : (∑ i, (ev i)⁻¹) = n*a := by dsimp [a]; field_simp
  have hx : x ev (n-1) = a⁻¹ := by
    apply x_of_equalizing_orientation
    · intro O ho
      let K := orientation ev O
      have ht : (∑ _i : Fin n, a) = ∑ i, K⁻¹ i i := by
        change _ = K⁻¹.trace
        rw [show K=orientation ev O from rfl,inverse_orientation O ho ev (fun i => (he i).ne'),
          universal_trace_orientation _ _ ho,hs]
        simp
      obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le univ_nonempty ht.le
      exact ⟨({i} : Finset (Fin n))ᶜ,by simp [card_compl],
        (universal_complement_singleton K i).le.trans (inv_anti₀ ha hi)⟩
    · obtain ⟨O,ho,hd⟩ := orientation_constant_diagonal (fun i => (ev i)⁻¹) a hs
      refine ⟨O,ho,?_⟩
      intro I hI
      have hc : Iᶜ.card=1 := by rw [card_compl,Fintype.card_fin,hI]; omega
      obtain ⟨i,hi⟩ := card_eq_one.mp hc
      have hI' := congrArg (fun J : Finset (Fin n) => Jᶜ) hi
      simp only [compl_compl] at hI'
      rw [hI',universal_complement_singleton,inverse_orientation O ho ev (fun j => (he j).ne'),hd i]
  rw [rho,hx,universal_y_codimension_one (by omega) ev he]
  exact div_self (inv_ne_zero ha.ne')

#print axioms universal_codimension_one
end VolumePaper.Model
