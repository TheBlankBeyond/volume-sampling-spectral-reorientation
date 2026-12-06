import VolumePaper.PairEndPhysicalGap
import VolumePaper.PairEndOrbitStrict
import VolumePaper.PairEndTetra

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped Topology BigOperators

def StrictCore {r d : ℕ} (U : RMat r d) (a : Fin d → ℝ) (p : Fin r → ℝ) (E q : ℝ) : Prop :=
  let C := U*diagonal a*Uᵀ
  ∀i j,i≠j →
    let M := C i i*C j j-C i j*C j i
    0<M ∧ q<E*(p i*C j j+p j*C i i)/M

private theorem cov_entry {r d : ℕ} (U : RMat r d) (a : Fin d → ℝ) (i j : Fin r) :
    (U*diagonal a*Uᵀ) i j=∑u,a u*(U i u*U j u) := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal,transpose_apply]
  exact sum_congr rfl (fun _ _ => by ring)

theorem strict_core_gap {d l : ℕ} (hg : 2≤l)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hd : ∀j,d<k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (a : Fin d → ℝ) (has : ∑i,a i=1)
    (hal : ∀i,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (a i)))
    (U : RMat l d) (hU : Parseval U) (p : Fin l → ℝ) (hp : ∀i,0<p i) (hps : ∑i,p i=1)
    (q : ℝ) (hE : 0<(1-∑i,(a i)^2)/2) (core : StrictCore U a p ((1-∑i,(a i)^2)/2) q) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ j in atTop, q+δ<rho (fun i => (w j i)⁻¹) (k j) := by
  apply concentrated_physical_gap (by omega) k hk hd w hw hs ord a has hal U hU p hp hps q hE
  let C := U*diagonal a*Uᵀ
  have ha (i) : 0≤a i := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=(0:ℝ))) (hal i)
    (fun j => (hw j _).le)
  have sym (i j) : C i j=C j i := by
    dsimp only [C]
    rw [cov_entry,cov_entry]
    exact sum_congr rfl (fun _ _ => by ring)
  have diag (i) : 0<C i i := by
    let l₀ : Fin l := ⟨0,by omega⟩
    let l₁ : Fin l := ⟨1,by omega⟩
    obtain ⟨j,hij⟩ : ∃j : Fin l,i≠j := by
      by_cases hi : i=l₀
      · exact ⟨l₁,by rw [hi]; intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)⟩
      · exact ⟨l₀,hi⟩
    have hh := (core i j hij).1
    change 0<C i i*C j j-C i j*C j i at hh
    rw [sym j i] at hh
    have hnon := (weighted_covariance_psd U a ha i i).1
    change 0≤C i i at hnon
    apply lt_of_le_of_ne hnon
    intro hz
    rw [←hz,zero_mul] at hh
    nlinarith only [hh,sq_nonneg (C i j)]
  change ∀i j,q*(C i i*C j j-C i j*C j i)<
    ((1-∑i,(a i)^2)/2)*(C i i*p j+C j j*p i)
  intro i j
  by_cases hij : i=j
  · subst j
    change q*(C i i*C i i-C i i*C i i)<_*(C i i*p i+C i i*p i)
    rw [sub_self,mul_zero]
    exact mul_pos hE (add_pos (mul_pos (diag i) (hp i)) (mul_pos (diag i) (hp i)))
  · obtain ⟨hm,hh⟩ := core i j hij
    have h := (lt_div_iff₀ hm).1 hh
    convert h using 1 <;> ring

theorem unequal_two_atom_gap {a : ℝ} (ha : 1/2<a) (hc : a≤2/3)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hk' : ∀j,0<k j)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (h₀ : Tendsto (fun j => w j 0) atTop (𝓝 a))
    (h₁ : Tendsto (fun j => w j 1) atTop (𝓝 (1-a))) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ j in atTop, 2/3+δ<rho (fun i => (w j i)⁻¹) (k j) := by
  obtain ⟨U,p,hU,hp,hps,H⟩ := unequal_two_atom_core ha hc
  let weights : Fin 2 → ℝ := ![a,1-a]
  have he : (1-∑i,(weights i)^2)/2=a*(1-a) := by simp [weights,Fin.sum_univ_two]; ring
  have hd (j) : 2<k j+2 := by have := hk' j; omega
  apply strict_core_gap (by decide) k hk hd w hw hs ord weights (by simp [weights,Fin.sum_univ_two])
    (fun i => by fin_cases i; exact h₀; exact h₁) U hU p hp hps (2/3)
  · rw [he]; exact mul_pos (by linarith) (by linarith)
  · rw [he]
    dsimp only [StrictCore]
    intro i j hij
    have hh := H i j hij
    dsimp only at hh ⊢
    let C := U*diagonal weights*Uᵀ
    have entry (i j : Fin 3) : C i j=a*(U i 0*U j 0)+(1-a)*(U i 1*U j 1) := by
      dsimp only [C]
      rw [cov_entry,Fin.sum_univ_two]; rfl
    have det : C i i*C j j-C i j*C j i=a*(1-a)*(U i 0*U j 1-U i 1*U j 0)^2 := by
      simp only [entry]; ring
    change 0<C i i*C j j-C i j*C j i ∧ 2/3<a*(1-a)*(p i*C j j+p j*C i i)/(C i i*C j j-C i j*C j i)
    rw [det,entry,entry]
    simpa only [pow_two] using hh

end VolumePaper.PairEnd

