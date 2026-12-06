import VolumePaper.MultiEndGaussianSimultaneous
import VolumePaper.MultiEndGaussianEnergy

namespace VolumePaper.MultiEnd
open Module Finset Matrix MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

/-- A single configuration avoiding all unordered distance tests controls
the actual inverse trace on every physical row subset, in any enumeration. -/
theorem raw_gram_of_row_tests {N t h s : ℕ} (hp : 0<h) (st : s≤t)
    (x : Fin N → EuclideanSpace ℝ (Fin t)) (f : Fin s ↪ Fin N)
    (avoid : ∀p : GaussianDistanceTest N t h,p.val.1.card+h=s →
      (fun i => x (gaussianTestLabels p (.inr i))) ∉ simultaneousDistanceEvent
        (fun j => x (gaussianTestLabels p (.inl j))) ((7/2:ℝ)*(t-p.val.1.card:ℕ))) :
    let M := rawColumns (x ∘ f)
    (Mᵀ*M).PosDef → (s-h:ℕ)/((7/2:ℝ)*(t-s+h:ℕ))≤(Mᵀ*M)⁻¹.trace := by
  classical
  let a := x ∘ f
  let M := rawColumns a
  let T := (7/2:ℝ)*(t-s+h:ℕ)
  change (Mᵀ*M).PosDef → (s-h:ℕ)/T≤(Mᵀ*M)⁻¹.trace
  intro sp
  have tp : 0<T := by
    have pos : 0<t-s+h := by omega
    dsimp [T]; positivity
  apply gram_trace_of_distance_count M sp T tp
  by_contra! many
  obtain ⟨H,sub,Hh⟩ := exists_subset_card_eq many.le
  have hs : h≤s := by
    have c := H.card_le_univ
    simpa [Hh] using c
  let A := Hᶜ.map f
  let B := H.map f
  have ca : A.card=s-h := by simp [A,card_compl,Hh]
  have cb : B.card=h := by simp [B,Hh]
  let p : GaussianDistanceTest N t h := ⟨(A,B),(disjoint_map f).mpr disjoint_compl_left,
    cb,by dsimp only; rw [ca]; omega⟩
  have liftable (z : Fin A.card ⊕ Fin h) : ∃j : Fin s,f j=gaussianTestLabels p z := by
    cases z with
    | inl j =>
      obtain ⟨i,_,e⟩ := mem_map.mp (gaussianTestLabels_left p j)
      exact ⟨i,e⟩
    | inr j =>
      obtain ⟨i,_,e⟩ := mem_map.mp (gaussianTestLabels_right p j)
      exact ⟨i,e⟩
  choose lift hl using liftable
  have inj : Function.Injective lift := by
    intro u v eq
    apply (gaussianTestLabels p).injective
    rw [←hl,←hl,eq]
  have card : Fintype.card (Fin A.card ⊕ Fin h)=Fintype.card (Fin s) := by
    simp only [Fintype.card_sum,Fintype.card_fin,ca]
    omega
  let e : Fin A.card ⊕ Fin h ≃ Fin s := Equiv.ofBijective lift
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩)
  have align (j) : a (e j)=x (gaussianTestLabels p j) := congrArg x (hl j)
  have large (i : Fin h) : T≤columnDistanceSq M (e (.inr i)) := by
    obtain ⟨j,hj,eq⟩ := mem_map.mp (gaussianTestLabels_right p i)
    have same : j=e (.inr i) := f.injective (eq.trans (hl _).symm)
    exact (mem_filter.mp (sub (same ▸ hj))).2.le
  have hit := batch_of_large_distances a e T large
  simp only [align] at hit
  have d : t-p.val.1.card=t-s+h := by change t-A.card=t-s+h; rw [ca]; omega
  apply avoid p (by change A.card+h=s; rw [ca]; omega)
  rwa [d]

theorem gaussian_raw_gram_from_distances {t h : ℕ} (hp : 0<h)
    (x : Fin (4*t) → EuclideanSpace ℝ (Fin t))
    (avoid : ∀p : GaussianDistanceTest (4*t) t h,
      (fun i => x (gaussianTestLabels p (.inr i))) ∉ simultaneousDistanceEvent
        (fun j => x (gaussianTestLabels p (.inl j))) ((7/2:ℝ)*(t-p.val.1.card:ℕ))) :
    ∀{s : ℕ},s≤t → ∀ f : Fin s ↪ Fin (4*t),
      let M := rawColumns (x ∘ f)
      (Mᵀ*M).PosDef →
      (s-h:ℕ)/((7/2:ℝ)*(t-s+h:ℕ))≤(Mᵀ*M)⁻¹.trace := by
  intro s st f
  exact raw_gram_of_row_tests hp st x f (fun p _ => avoid p)

#print axioms gaussian_raw_gram_from_distances
end VolumePaper.MultiEnd
