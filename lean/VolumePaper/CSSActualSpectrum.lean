import VolumePaper.CSSOriented

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

theorem dataGram_posSemidef {m n : ℕ} (X : RMat m n) : (Xᵀ*X).PosSemidef := by
  simpa only [conjTranspose,star_trivial] using posSemidef_conjTranspose_mul_self X

/-- Nonincreasing eigenvalues of the actual real data Gram, including its
zero eigenvalues. The codomain remains real. -/
def dataEigenvalues {m n : ℕ} (X : RMat m n) (i : Fin n) : ℝ :=
  (dataGram_posSemidef X).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

theorem dataGram_eigenorientation {m n : ℕ} (X : RMat m n) :
    (∀ i,0≤dataEigenvalues X i) ∧ Antitone (dataEigenvalues X) ∧
    ∃ O : Square n, Orthogonal O ∧ Xᵀ*X=orientation (dataEigenvalues X) O := by
  let K := Xᵀ*X
  let hK := dataGram_posSemidef X
  let H := hK.isHermitian
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  let V : Square n := H.eigenvectorUnitary
  let O := V.submatrix id e
  have val (j : Fin n) : dataEigenvalues X j=H.eigenvalues (e j) := by
    simp [dataEigenvalues,Matrix.IsHermitian.eigenvalues,e,H,hK]
  refine ⟨fun i => ?_,fun _ _ hi => H.eigenvalues₀_antitone hi, O,?_,?_⟩
  · rw [val]
    exact hK.eigenvalues_nonneg _
  · have ht : Vᵀ*V=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
    ext i j
    have eq := congrArg (fun M : Square n => M (e i) (e j)) ht
    simpa [O,Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff] using eq
  · have h : K=orientation H.eigenvalues V := H.spectral_theorem
    refine h.trans ?_
    ext i j
    simp only [pairtail_orient_entry,O,submatrix_apply,id_eq,val]
    exact (e.sum_comp (fun t => (V i t * H.eigenvalues t)*V j t)).symm

def dataTail {m n : ℕ} (X : RMat m n) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if k ≤ i.val then dataEigenvalues X i else 0

/-- The unrestricted upper inequality of manuscript Theorem 12.1,
on all real rectangular matrices and every admissible finite k. -/
theorem refined_css_projection_bound {m n k : ℕ} (X : RMat m n) (hk : 2≤k) (hkn : k<n) :
    ∃ I : Finset (Fin n), I.card=k ∧
      projectionLoss X I≤((k:ℝ)+1)*dataTail X k -
        2/3*(dataTail X k-dataEigenvalues X ⟨k,hkn⟩) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  have kd : k=d+2 := by omega
  clear hd
  subst k
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  have hq : 0<q := by omega
  obtain ⟨hs,ha,O,hO,hG⟩ := dataGram_eigenorientation X
  obtain ⟨I,hI,h⟩ := css_projection_oriented (m:=m) (d:=d) (q:=q)
    hq X (dataEigenvalues X) hs ha O hO hG
  refine ⟨I,hI,?_⟩
  have eq : dataTail X (d+2)=∑ j : Fin q,dataEigenvalues X (j.natAdd (d+2)) := by
    rw [dataTail,Fin.sum_univ_add]
    have hzero (i : Fin (d+2)) : ¬ d+2 ≤ (i.castAdd q).val := not_le_of_gt i.isLt
    have hle (i : Fin q) : d+2 ≤ (i.natAdd (d+2)).val := Nat.le_add_right _ _
    simp only [if_neg (hzero _),if_pos (hle _),sum_const_zero,zero_add]
  rw [eq]
  have ei : (⟨d+2,hkn⟩ : Fin (d+2+q)) = (⟨0,hq⟩ : Fin q).natAdd (d+2) :=
    Fin.ext (by simp)
  rw [ei]
  convert h using 1
  push_cast
  ring

#print axioms refined_css_projection_bound
end
end VolumePaper.CSSEnd
