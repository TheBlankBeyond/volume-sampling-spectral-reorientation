import VolumePaper.FixedEndPairStrictTrace
import VolumePaper.FixedEndPairFlatOrbit

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.PairEnd
open scoped BigOperators
noncomputable section

/-- Convert uniform bounds on three head-cell costs and the actual
assigned tail masses to strictness of the positive-spectrum physical
ratio, in a finite dimension, including every same-cell pair. -/
theorem grouped_inverse_strict {k : ℕ} (d : Fin 3→ℕ)
    (rows : (Σ g,Fin (d g+1))≃Fin (k+2)) (axes : (Fin 3⊕(Σ g,Fin (d g)))≃Fin (k+2))
    (w : Fin (k+2)→ℝ) (wp : ∀i,0<w i) (mass : ∑i,w i=1)
    (sort : ∀g,Antitone (fun j => w (axes (.inr ⟨g,j⟩)))) (V : Square 3) (vo : Orthogonal V)
    (θ : ℝ) (θp : 0≤θ) (θ1 : θ≤1) :
    let K := orientation (fun g => w (axes (.inl g))) V
    let N := fun g => ((d g+1:ℕ):ℝ)
    let p := fun g => N g/((k+2:ℕ):ℝ)
    let T := fun g => (1+4/(d g:ℝ))*(∑ j : Fin (d g),w (axes (.inr ⟨g,j⟩)))
    let e := elementary w 2
    (∀g,1/4≤K g g ∧ K g g≤1/2 ∧ 1/16≤e*p g ∧ T g≤1/100) →
    (∀g h : Fin 3,g≠h → ∀ ni nj : ℝ,0≤ni → 0≤nj → ni≤T g → nj≤T h →
      θ*(twoMinor K g h+K h h*ni+K g g*nj+ni*nj)<
        e*((p g*K h h+p h*K g g)+p h*ni+p g*nj)) →
    ((k+2:ℕ):ℝ)*θ/((k:ℝ)+1)<rho (fun i => (w i)⁻¹) k := by
  classical
  let K := orientation (fun g => w (axes (.inl g))) V
  let N (g : Fin 3) : ℝ := (d g+1:ℕ)
  let n : ℝ := (k+2:ℕ)
  let p (g : Fin 3) := N g/n
  let T (g : Fin 3) := (1+4/(d g:ℝ))*(∑ j : Fin (d g),w (axes (.inr ⟨g,j⟩)))
  let e := elementary w 2
  dsimp only
  intro fin cross
  obtain ⟨O,U,ho,cap,off,within,between⟩ := grouped_inverse_head_orbit d rows axes w (fun j => (wp j).le) sort V vo
  have Np (g : Fin 3) : 0<N g := by dsimp [N]; positivity
  have np : 0<n := by dsimp [n]; positivity
  have sym (g h : Fin 3) : K h g=K g h := by
    simpa only [K] using (orientation_posDef _ (fun i => wp (axes (.inl i))) V vo).isHermitian.apply g h
  refine physical_inverse_pair_strict w wp mass O ho θ ?_
  intro i j ne
  obtain ⟨⟨g,x⟩,rfl⟩ := rows.surjective i
  obtain ⟨⟨h,y⟩,rfl⟩ := rows.surjective j
  by_cases gh : g=h
  · subst h
    have G := fin g
    exact same_scaled_merit (Np g) np (rfl : p g=N g/n) G.2.2.1 G.1 G.2.1 θp θ1
      (cap g x).1 (cap g y).1 ((cap g x).2.trans G.2.2.2) ((cap g y).2.trans G.2.2.2)
      (off g x y) (within g x x) (within g y y) (within g x y)
  · have C := cross g h gh _ _ (cap g x).1 (cap h y).1 (cap g x).2 (cap h y).2
    change θ*(twoMinor K g h+_+_+_)<_ at C
    rw [twoMinor,sym g h,←sq] at C
    exact cross_scaled_merit (Np g) (Np h) np (rfl : p g=N g/n) (rfl : p h=N h/n)
      (within g x x) (within h y y) (between g h gh x y) C

end
end VolumePaper.FixedEnd.PairLocal

