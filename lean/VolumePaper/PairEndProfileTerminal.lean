import VolumePaper.PairEndPositiveTail
import VolumePaper.PairEndCoverComplete
import VolumePaper.PairEndProfileFinite
import VolumePaper.PairEndElementaryLimit
import VolumePaper.PairEndZeroTerminal

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

theorem low_profile_terminal {k R D : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hn : ∀j,3+R j+D j=k j+2) (hD : ∀j,0<D j) (hDg : Tendsto D atTop atTop)
    (hR : Tendsto R atTop atTop) (hshare : Tendsto (fun j => (D j:ℝ)/(k j+2:ℕ)) atTop (𝓝 1))
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ho : ∀j,Antitone (w j))
    (A : Fin 3 → ℝ) {L e W : ℝ} (hL : L≤2/3)
    (hal : ∀i,Tendsto (fun j => leadingThree (w j) (by have := hn j; omega) i) atTop (𝓝 (A i)))
    (hv : Tendsto (fun j => ∑i,reserveSlice (w j) (R j) (D j) (hn j) i) atTop (𝓝 W))
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L))
    (hem : Tendsto (fun j => elementary (w j) 2) atTop (𝓝 e)) :
    A 0=1/2 ∧ A 1=1/2 ∧ L=2/3 := by
  let a (j) := leadingThree (w j) (show 3≤k j+2 by have := hn j; omega)
  let β j := diffuseSlice (w j) (R j) (D j) (hn j)
  let δ j := β j ⟨0,hD j⟩
  let v j := ∑i,reserveSlice (w j) (R j) (D j) (hn j) i
  let s := ∑i,A i
  let r := 1-s-W
  have HH j := slice_prefix_estimates (hn j) (hD j) (w j) (hw j) (hs j) (ho j)
  have HB j := descending_elementary_bounds (w j) (hw j) (hs j) (ho j)
  have hM := tendsto_finsetSum univ (fun i _ => hal i)
  have hr : Tendsto (fun j => ∑i,β j i) atTop (𝓝 r) := by
    apply (((tendsto_const_nhds (x:=(1:ℝ))).sub hM).sub hv).congr
    intro j
    have h := (HH j).1
    change (∑i,a j i)+v j+(∑i,β j i)=1 at h
    change 1-(∑i,a j i)-v j=∑i,β j i
    linarith only [h]
  have nr : 0≤r := le_of_tendsto_of_tendsto' tendsto_const_nhds hr (fun j => sum_nonneg (fun i _ => (hw j _).le))
  have nW : 0≤W := le_of_tendsto_of_tendsto' tendsto_const_nhds hv (fun j => (HH j).2.1)
  have he₁ : e≤1 := le_of_tendsto_of_tendsto' hem tendsto_const_nhds (fun j => (HH j).2.2.2.2.1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hRg : Tendsto (fun j => (R j:ℝ)+1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hR).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_inv_atTop_zero.comp hRg)
    · exact fun j => (hw j _).le
    · exact fun j => (HH j).2.2.2.2.2.2.1
  have nz (i : Fin 3) : 0≤A i := le_of_tendsto_of_tendsto' tendsto_const_nhds (hal i) (fun j => (hw j _).le)
  have order : Antitone A := fun i j hij => le_of_tendsto_of_tendsto' (hal j) (hal i)
    (fun z => ho z (show Fin.castLE (show 3≤k z+2 by have := hn z; omega) i≤Fin.castLE _ j from hij))
  have h0 : Tendsto (fun j => w j 0) atTop (𝓝 (A 0)) := hal 0
  have H1 := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=(1:ℝ))).sub h0) hρ
    (fun j => (le_max_left ..).trans (HB j).1)
  have H2 := le_of_tendsto_of_tendsto' h0 hρ (fun j => (le_max_right ..).trans (HB j).1)
  have nA : 1/3≤A 0 ∧ A 0≤2/3 := ⟨by linarith only [H1,hL],H2.trans hL⟩
  have hE := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=(1:ℝ))).sub h0) (hem.const_mul 2)
    (fun j => (HH j).2.2.2.2.2.1)
  have epos : 0<e := by linarith only [hE,nA.2]
  have g₁ := le_of_tendsto_of_tendsto' (hem.const_mul 2) hρ (fun j => (HB j).2.1)
  have g₂ := le_of_tendsto_of_tendsto' hem (hρ.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub h0))
    (fun j => (HB j).2.2)
  have hmoment := (((((tendsto_const_nhds (x:=(1:ℝ))).sub ((hal 0).pow 2)).sub
    ((hal 1).pow 2)).sub ((hal 2).pow 2)).sub (hv.mul ((hal 2).min hv))).sub hδ
  have hmoment' := le_of_tendsto_of_tendsto' hmoment (hem.const_mul 2) (fun j => (HH j).2.2.2.2.2.2.2)
  rw [sub_zero] at hmoment'
  have hsum : A 0+A 1+A 2+(W+r)=1 := by dsimp [r,s]; rw [Fin.sum_univ_three]; ring
  have e₀ : elementary A 2=A 0*(A 1+A 2)+A 1*A 2 := by
    have eq := esp_two_moment A univ
    change 2*elementary A 2=(∑i,A i)^2-∑i,(A i)^2 at eq
    simp only [Fin.sum_univ_three] at eq
    linarith only [eq]
  by_cases ht : 0<W+r
  · exfalso
    obtain hh|hh|⟨j,hj,hj',hj''⟩ := Cover.inverse_core_mass_alternatives nA (nz 2)
      (order (show (1:Fin 3)≤2 by decide)) (order (show (0:Fin 3)≤1 by decide)) ht.le
      ⟨nW,by linarith only [nr]⟩ hsum ⟨epos.le,he₁⟩ hmoment'
    · linarith only [hh,g₁,hL]
    · have HH' := mul_le_mul_of_nonneg_right hL (show 0≤1-A 0 by linarith only [nA.2])
      nlinarith only [hh,g₂,HH']
    · have eq : 1-(W+r)=s := by dsimp only [r]; ring
      rw [eq,show W+r-W=r by ring,←e₀] at hj''
      exact positive_tail_blocks_exclude hk hn hD hDg hshare w hw hs ho A epos hL nW nr ht
        (by dsimp only [r,s]; ring) nA.1 (fun i => ⟨nz i,order (Fin.zero_le _)⟩)
        (div_pos (by exact_mod_cast (show 0<j by omega)) (by norm_num)) hj'' hal hδ hr hρ hem
  · have hm : A 0+A 1+A 2=1 := by linarith only [hsum,le_of_not_gt ht,nW,nr]
    apply concentrated_low_profile hL nA.2 (nz 2) (order (show (1:Fin 3)≤2 by decide))
      (order (show (0:Fin 3)≤1 by decide)) hm k hk (fun j => by have := hn j; have := hD j; omega)
      w hw hs ho _ hρ
    intro i
    fin_cases i <;> first | exact hal 0 | exact hal 1 | exact hal 2

end VolumePaper.PairEnd
