import VolumePaper.PairEndThreeRigidity
import VolumePaper.PairEndSufficiency
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail
open scoped Topology BigOperators

theorem rho_permute {n : ℕ} (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    rho (v ∘ σ) k=rho v k := by
  have perm (a : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (O : Square n) (hO : Orthogonal O) :
      ∃ Q : Square n, Orthogonal Q ∧ orientation (a ∘ e) Q=orientation a O := by
    let Q := O.submatrix id e
    have hQ : Orthogonal Q := by
      ext i j
      have h := congrArg (fun M : Square n => M (e i) (e j)) hO
      change (Oᵀ*O) (e i) (e j)=(1 : Square n) (e i) (e j) at h
      simpa [Q,Matrix.mul_apply,transpose_apply,Matrix.submatrix_apply,Matrix.one_apply] using h
    refine ⟨Q,hQ,?_⟩
    ext i j
    simp only [pairtail_orient_entry,Q,Matrix.submatrix_apply,id_eq,Function.comp_apply]
    exact Equiv.sum_comp e (fun u => O i u*a u*O j u)
  have X : x (v ∘ σ) k=x v k := by
    unfold x
    congr 1
    ext z
    constructor
    · rintro ⟨O,hO,rfl⟩
      obtain ⟨Q,hQ,H⟩ := perm (v ∘ σ) σ.symm O hO
      have eq : (v ∘ σ) ∘ σ.symm=v := by ext; simp
      rw [eq] at H
      exact ⟨Q,hQ,by rw [H]⟩
    · rintro ⟨O,hO,rfl⟩
      obtain ⟨Q,hQ,H⟩ := perm v σ O hO
      exact ⟨Q,hQ,by rw [H]⟩
  simp only [rho,X,y,universal_elementary_permute]

theorem descending_weight_window {k : ℕ → ℕ} (w : ∀ j, Fin (k j+2) → ℝ)
    (hw : ∀ j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    {a : ℝ} (ha : Tendsto (fun j => w j 0) atTop (𝓝 a))
    (hr : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3))) :
    1/3≤a ∧ a≤2/3 := by
  let v (j) := w j ∘ Fin.revPerm
  have hv (j i) : 0<v j i := hw j _
  have hsum (j) : ∑i,v j i=1 := (Equiv.sum_comp Fin.revPerm (w j)).trans (hs j)
  have ho (j) : Monotone (v j) := fun _ _ h => ord j (Fin.rev_le_rev.mpr h)
  apply inverse_largest_weight_window v hv hsum ho
  · simpa [v] using ha
  · apply hr.congr
    intro j
    exact (rho_permute (fun i => (w j i)⁻¹) Fin.revPerm (k j)).symm

private theorem no_gap {R : ℕ → ℝ} (h : Tendsto R atTop (𝓝 (2/3))) :
    ¬∃ δ : ℝ,0<δ ∧ ∀ᶠ j in atTop, 2/3+δ<R j := by
  rintro ⟨δ,hd,hδ⟩
  obtain ⟨_,H,H'⟩ := (hδ.and ((tendsto_order.1 h).2 (2/3+δ) (by linarith))).exists
  exact (lt_asymm H H')

theorem concentrated_limit_necessity {a b c : ℝ} (hm : a+b+c=1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,3<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (hal : ∀i : Fin 3,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (![a,b,c] i)))
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3))) :
    a=1/2 ∧ b=1/2 ∧ c=0 := by
  have h0 : Tendsto (fun j => w j 0) atTop (𝓝 a) := hal 0
  have h1 : Tendsto (fun j => w j 1) atTop (𝓝 b) := hal 1
  have h2 := hal 2
  have cen := descending_weight_window w hw hs ord h0 hρ
  have nonneg : 0≤c := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=(0:ℝ))) h2 (fun j => (hw j _).le)
  have hba : b≤a := le_of_tendsto_of_tendsto' h1 h0 (fun j => ord j (Fin.zero_le _))
  have hcb : c≤b := le_of_tendsto_of_tendsto' h2 h1 (fun j => ord j (show (1 : Fin (k j+2))≤_
    from by change 1≤(2:Fin 3).val; decide))
  by_cases hc : c=0
  · have ha : a=1/2 := by
      by_contra hn
      have hx : 1/2<a := lt_of_le_of_ne (by linarith only [hm,hc,hba]) (Ne.symm hn)
      have HB : b=1-a := by linarith only [hm,hc]
      rw [HB] at h1
      exact no_gap hρ (unequal_two_atom_gap hx cen.2 k hk (fun j => by have := hd j; omega) w hw hs ord h0 h1)
    exact ⟨ha,by linarith only [hm,hc,ha],hc⟩
  have hc' : 0<c := lt_of_le_of_ne nonneg (Ne.symm hc)
  exfalso
  apply no_gap hρ
  rcases hcb.eq_or_lt with hb|hb
  · subst c
    apply repeated_three_atom_gap (A:=b) (v:=a) hc' (hc'.trans_le hba)
      (by linarith only [cen.2,hm]) (by linarith only [hm]) (Equiv.refl _) k hk hd w hw hs ord
    exact hal
  rcases hba.eq_or_lt with he|he
  · subst b
    apply repeated_three_atom_gap (A:=a) (v:=c) (hc'.trans hb) hc'
      (by linarith only [hc',hb]) (by linarith only [hm]) Fin.revPerm k hk hd w hw hs ord
    intro i
    fin_cases i <;> first | exact hal 0 | exact hal 1 | exact hal 2
  exact distinct_three_atom_gap hc' hb he cen.2 hm k hk hd w hw hs ord hal

/-- Once the largest three normalized inverse weights carry asymptotically
all mass, convergence of the true game to two thirds forces both leading
atoms to converge to one half. No convergence of the individual head
coordinates is assumed. -/
theorem concentrated_sequence_necessity (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : ∀j,3<k j+2) (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (hM : Tendsto (fun j => ∑i : Fin 3,w j (Fin.castLE (hd j).le i)) atTop (𝓝 1))
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3))) :
    Tendsto (fun j => w j 0) atTop (𝓝 (1/2)) ∧ Tendsto (fun j => w j 1) atTop (𝓝 (1/2)) := by
  let v (j : ℕ) (i : Fin 3) : Set.Icc (0:ℝ) 1 := ⟨w j (Fin.castLE (hd j).le i),(hw j _).le,
    by rw [←hs j]; exact single_le_sum (fun t _ => (hw j t).le) (mem_univ _)⟩
  have pair : Tendsto (fun j => (w j 0,w j 1)) atTop (𝓝 ((1/2:ℝ),(1/2:ℝ))) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨A,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun j => v (ns j))
    let J := ns ∘ φ
    have hJ : Tendsto J atTop atTop := hns.comp hφ.tendsto_atTop
    have coord (i : Fin 3) : Tendsto (fun j => w (J j) (Fin.castLE (hd (J j)).le i)) atTop
        (𝓝 (A i:ℝ)) := by
      have H : Continuous (fun f : Fin 3 → Set.Icc (0:ℝ) 1 => (f i:ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      exact H.continuousAt.tendsto.comp hlim
    have Hsum := tendsto_finsetSum (univ : Finset (Fin 3)) (fun i _ => coord i)
    have eq : (A 0:ℝ)+(A 1:ℝ)+(A 2:ℝ)=1 := by
      have he := tendsto_nhds_unique Hsum (hM.comp hJ)
      rwa [Fin.sum_univ_three] at he
    have lim (i : Fin 3) : Tendsto (fun j => w (J j) (Fin.castLE (hd (J j)).le i)) atTop
        (𝓝 (![(A 0:ℝ),(A 1:ℝ),(A 2:ℝ)] i)) := by
      fin_cases i <;> first | exact coord 0 | exact coord 1 | exact coord 2
    have H := concentrated_limit_necessity eq (k ∘ J) (hk.comp hJ) (fun j => hd (J j))
      (fun j => w (J j)) (fun j => hw (J j)) (fun j => hs (J j)) (fun j => ord (J j)) lim (hρ.comp hJ)
    have h₀ := coord 0
    have h₁ := coord 1
    rw [H.1] at h₀
    rw [H.2.1] at h₁
    exact ⟨φ,h₀.prodMk_nhds h₁⟩
  exact ⟨continuous_fst.continuousAt.tendsto.comp pair,continuous_snd.continuousAt.tendsto.comp pair⟩

theorem concentrated_inverse_iff (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hd : ∀j,3<k j+2) (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (hM : Tendsto (fun j => ∑i : Fin 3,w j (Fin.castLE (hd j).le i)) atTop (𝓝 1)) :
    Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3)) ↔
    Tendsto (fun j => w j 0) atTop (𝓝 (1/2)) ∧ Tendsto (fun j => w j 1) atTop (𝓝 (1/2)) := by
  refine ⟨concentrated_sequence_necessity k hk hd w hw hs ord hM,?_⟩
  rintro ⟨h₀,h₁⟩
  exact inverse_equal_atoms_sufficient hk (fun j => by have := hd j; omega) w hw hs ord h₀ h₁


end VolumePaper.PairEnd

