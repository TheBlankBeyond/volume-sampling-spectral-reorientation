import VolumePaper.PairEndRigidityCases

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped Topology BigOperators

private theorem triple_entry {r : ℕ} (U : RMat r 3) (a b c : ℝ) (i j : Fin r) :
    (U*diagonal ![a,b,c]*Uᵀ) i j =
      a*(U i 0*U j 0)+b*(U i 1*U j 1)+c*(U i 2*U j 2) := by
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  simp only [Matrix.mul_diagonal,transpose_apply,
    show (![a,b,c] : Fin 3 → ℝ) 0=a from rfl, show (![a,b,c] : Fin 3 → ℝ) 1=b from rfl,
    show (![a,b,c] : Fin 3 → ℝ) 2=c from rfl]
  ring

private theorem triple_E (a b c : ℝ) (hs : a+b+c=1) :
    (1-∑i : Fin 3,(![a,b,c] i)^2)/2=a*b+a*c+b*c := by
  rw [Fin.sum_univ_three]
  change (1-(a^2+b^2+c^2))/2=_
  nlinarith only [congrArg (fun v : ℝ => v^2) hs]

theorem repeated_strict_core {A v : ℝ} (hA : 0<A) (hv : 0<v) (hr : v≤4*A) (hs : 2*A+v=1) :
    ∃ (U : RMat 4 3) (p : Fin 4 → ℝ),Parseval U ∧ (∀i,0<p i) ∧ (∑i,p i)=1 ∧
      StrictCore U ![v,A,A] p (A^2+2*A*v) (2/3) := by
  obtain ⟨U,p,hU,hp,hps,H⟩ := repeated_three_atom_core hA hv hr hs
  refine ⟨U,p,hU,hp,hps,?_⟩
  dsimp only [StrictCore]
  intro i j hij
  have hh := H i j hij
  dsimp only at hh ⊢
  simp only [triple_entry] at *
  have sy : v*(U j 0*U i 0)+A*(U j 1*U i 1)+A*(U j 2*U i 2) =
      v*(U i 0*U j 0)+A*(U i 1*U j 1)+A*(U i 2*U j 2) := by ring
  rw [sy]
  simpa only [pow_two,mul_add,add_assoc] using hh

theorem distinct_strict_core {a b c : ℝ} (hc : 0<c) (hbc : c<b) (hab : b<a)
    (hhi : a≤2/3) (hs : a+b+c=1) :
    ∃ (U : RMat 3 3) (p : Fin 3 → ℝ),Parseval U ∧ (∀i,0<p i) ∧ (∑i,p i)=1 ∧
      StrictCore U ![a,b,c] p (a*b+a*c+b*c) (2/3) := by
  obtain ⟨U,p,q,r,hU,hp,hq,hr,hps,h01,h02,h12⟩ := strict_distinct_three_atom_core hc hbc hab hhi hs
  let V : Fin 3 → ℝ := ![p,q,r]
  let C := U*diagonal ![a,b,c]*Uᵀ
  let E := a*b+a*c+b*c
  let ok (i j : Fin 3) := 0<C i i*C j j-C i j*C j i ∧
    2/3<E*(V i*C j j+V j*C i i)/(C i i*C j j-C i j*C j i)
  have sy (i j) : C j i=C i j := by dsimp only [C]; rw [triple_entry,triple_entry]; ring
  have pair (i j : Fin 3) (h : 0<C i i*C j j-(C i j)^2 ∧
        2/3<E*(V i*C j j+V j*C i i)/(C i i*C j j-(C i j)^2)) : ok i j := by
    dsimp only [ok]
    rw [sy i j,←pow_two]
    exact h
  have h₁ : ok 0 1 := pair _ _ (by simpa only [C,triple_entry] using h01)
  have h₂ : ok 0 2 := pair _ _ (by simpa only [C,triple_entry] using h02)
  have h₃ : ok 1 2 := pair _ _ (by simpa only [C,triple_entry] using h12)
  have reverse (i j) (h : ok i j) : ok j i := by
    dsimp only [ok] at h ⊢
    simpa only [mul_comm (C j j) (C i i),mul_comm (C j i) (C i j),add_comm (V j*C i i) (V i*C j j)] using h
  refine ⟨U,V,hU,?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hp | exact hq | exact hr
  · rw [Fin.sum_univ_three]; exact hps
  · dsimp only [StrictCore]
    intro i j hij
    change ok i j
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (hij rfl)
      | exact h₁
      | exact h₂
      | exact h₃
      | exact reverse _ _ h₁
      | exact reverse _ _ h₂
      | exact reverse _ _ h₃

theorem distinct_three_atom_gap {a b c : ℝ} (hc : 0<c) (hbc : c<b) (hab : b<a)
    (hhi : a≤2/3) (hm : a+b+c=1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,3<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (hal : ∀i : Fin 3,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (![a,b,c] i))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ j in atTop, 2/3+δ<rho (fun i => (w j i)⁻¹) (k j) := by
  obtain ⟨U,p,hU,hp,hps,hh⟩ := distinct_strict_core hc hbc hab hhi hm
  apply strict_core_gap (by decide) k hk hd w hw hs ord ![a,b,c] (by rw [Fin.sum_univ_three]; exact hm)
    hal U hU p hp hps (2/3)
  · rw [triple_E _ _ _ hm]
    have hb := hc.trans hbc
    have ha := hb.trans hab
    positivity
  · simpa only [triple_E _ _ _ hm] using hh

private theorem permute_core {l d : ℕ} (a : Fin d → ℝ) (U : RMat l d) (hU : Parseval U)
    (p : Fin l → ℝ) {E q : ℝ} (h : StrictCore U a p E q) (σ : Fin d ≃ Fin d) :
    Parseval (U.submatrix id σ) ∧ StrictCore (U.submatrix id σ) (a ∘ σ) p E q := by
  let V := U.submatrix id σ
  have pV : Parseval V := by
    ext i j
    have hh := congrArg (fun M : RMat d d => M (σ i) (σ j)) hU
    change (Uᵀ*U) (σ i) (σ j)=(1 : RMat d d) (σ i) (σ j) at hh
    simpa [V,Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.one_apply] using hh
  have eq : V*diagonal (a ∘ σ)*Vᵀ=U*diagonal a*Uᵀ := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,V,Matrix.submatrix_apply,id_eq,Function.comp_apply]
    exact σ.sum_comp (fun k => U i k*a k*U j k)
  refine ⟨pV,?_⟩
  change StrictCore V (a ∘ σ) p E q
  dsimp only [StrictCore] at h ⊢
  rw [eq]
  exact h

/-- The exceptional atom may be the largest or the smallest. The finite
spectra are sorted in their usual order, and σ identifies their limit. -/
theorem repeated_three_atom_gap {A v : ℝ} (hA : 0<A) (hv : 0<v) (hr : v≤4*A) (hm : 2*A+v=1)
    (σ : Fin 3 ≃ Fin 3) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,3<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (hal : ∀i : Fin 3,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (![v,A,A] (σ i)))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ j in atTop, 2/3+δ<rho (fun i => (w j i)⁻¹) (k j) := by
  let a : Fin 3 → ℝ := ![v,A,A]
  obtain ⟨U,p,hU,hp,hps,H⟩ := repeated_strict_core hA hv hr hm
  obtain ⟨hV,hcore⟩ := permute_core a U hU p H σ
  have hsum : ∑i,(a ∘ σ) i=1 := by
    rw [show (∑i,(a ∘ σ) i)=∑i,a i from σ.sum_comp a,Fin.sum_univ_three]
    change v+A+A=1
    linarith only [hm]
  have hE : (1-∑i,((a ∘ σ) i)^2)/2=A^2+2*A*v := by
    rw [show (∑i,((a ∘ σ) i)^2)=∑i,(a i)^2 from σ.sum_comp (fun i => (a i)^2)]
    have H' := triple_E v A A (by linarith only [hm])
    change (1-∑i,(![v,A,A] i)^2)/2=_
    rw [H']; ring
  apply strict_core_gap (by decide) k hk hd w hw hs ord (a ∘ σ) hsum hal _ hV p hp hps (2/3)
  · rw [hE]; positivity
  · rwa [hE]

end VolumePaper.PairEnd

