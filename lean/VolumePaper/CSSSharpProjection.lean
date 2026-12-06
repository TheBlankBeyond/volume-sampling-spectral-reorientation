import VolumePaper.CSSActualSpectrum

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

private theorem dataEigenvalues_of_ordered_orientation {p n : ℕ} (X : RMat p n)
    (v : Fin n → ℝ) (hv : Antitone v) (O : Square n) (hO : Orthogonal O)
    (hX : Xᵀ*X=orientation v O) :
    dataEigenvalues X=v := by
  classical
  have hchar : (Xᵀ*X).charpoly=(diagonal v).charpoly := by
    rw [hX,orientation,charpoly_mul_comm,←Matrix.mul_assoc,
      show Oᵀ*O=1 from hO,Matrix.one_mul]
  have roots : (Xᵀ*X).charpoly.roots=univ.val.map v := by
    rw [hchar,charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  let H := (dataGram_posSemidef X).isHermitian
  have s := H.sort_roots_charpoly_eq_eigenvalues₀
  have sorted : ((univ.val.map v).map (RCLike.re : ℝ → ℝ)).sort (· ≥ ·) =
      List.ofFn v := by
    simp_rw [Fin.univ_val_map,Multiset.map_coe,List.map_ofFn,RCLike.re_to_real,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ←List.sortedGE_iff_pairwise]
    exact hv.sortedGE_ofFn
  rw [roots,sorted] at s
  funext j
  have e := congrArg (fun l : List ℝ => l[j.val]?) s
  have J : j.val < Fintype.card (Fin n) := by simpa using j.isLt
  simpa [List.getElem?_ofFn,j.isLt,J,dataEigenvalues,H] using e.symm

/-- Sharpness of the uniform coefficient for the actual projection loss
and actual ordered data spectrum, already with a square six-column example. -/
theorem css_uniform_coefficient_sharp {c : ℝ} (hc : 2/3<c) :
    ∃ X : Square 6, ∀ I : Finset (Fin 6), I.card=2 →
      3*dataTail X 2-c*(dataTail X 2-dataEigenvalues X ⟨2,by decide⟩) <
        projectionLoss X I := by
  obtain ⟨t,ht,O,hO,h⟩ := css_sharp_on_positive_gram hc
  let v := matchedSpectrum (Fin.castLEEmb (by decide : 6-2≤6)) t
  let X : Square 6 := diagonal (fun i => Real.sqrt (v i))*Oᵀ
  have hpos (i : Fin 6) : 0<v i := by
    unfold v matchedSpectrum
    apply inv_pos.mpr
    split <;> linarith
  have gram : Xᵀ*X=orientation v O := by
    simp only [X,transpose_mul,transpose_transpose,diagonal_transpose]
    have d : diagonal (fun i => Real.sqrt (v i))*diagonal (fun i => Real.sqrt (v i))=diagonal v := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (hpos i).le
    change O*diagonal (fun i => Real.sqrt (v i))*(diagonal (fun i => Real.sqrt (v i))*Oᵀ)=_
    rw [show O*diagonal (fun i => Real.sqrt (v i))*(diagonal (fun i => Real.sqrt (v i))*Oᵀ)
        = O*(diagonal (fun i => Real.sqrt (v i))*diagonal (fun i => Real.sqrt (v i)))*Oᵀ by
      simp only [Matrix.mul_assoc],d]
    rfl
  have pos : (Xᵀ*X).PosDef := gram.symm ▸ orientation_posDef v hpos O hO
  let e : Fin 6 ≃ Fin 6 := Equiv.addRight (4:Fin 6)
  let u : Fin 6 → ℝ := fun i => if i.val<2 then t⁻¹ else (1+t)⁻¹
  have mem (i : Fin 6) :
      i ∈ matchedPositions (Fin.castLEEmb (by decide : 6-2≤6)) ↔ i.val<4 := by
    unfold matchedPositions
    constructor
    · intro hi
      obtain ⟨a,_,ha⟩ := mem_map.mp hi
      have hv := congrArg Fin.val ha
      change a.val=i.val at hv
      have := a.isLt
      omega
    · intro hi
      exact mem_map.mpr ⟨⟨i.val,hi⟩,mem_univ _,Fin.ext rfl⟩
  have eqv (i : Fin 6) : v (e i)=u i := by
    unfold v matchedSpectrum u
    simp only [mem]
    fin_cases i <;> norm_num [e,Fin.add_def,add_comm]
  let Q := O.submatrix id e
  have hQ : Orthogonal Q := by
    ext i j
    have eq := congrArg (fun M : Square 6 => M (e i) (e j)) hO
    simpa [Q,Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff] using eq
  have gr : Xᵀ*X=orientation u Q := by
    rw [gram]
    ext i j
    simp only [pairtail_orient_entry,Q,submatrix_apply,id_eq]
    simp_rw [←eqv]
    exact (e.sum_comp (fun a => O i a * v a * O j a)).symm
  have hanti : Antitone u := by
    intro i j hij
    have le : (1+t)⁻¹≤t⁻¹ := inv_anti₀ ht (by linarith)
    unfold u
    split_ifs <;> first | exact le_rfl | exact le | omega
  have spec := dataEigenvalues_of_ordered_orientation X u hanti Q hQ gr
  have tail : dataTail X 2=4/(1+t) := by
    rw [dataTail,spec]
    simp [Fin.sum_univ_succ,u]
    ring
  have eig : dataEigenvalues X ⟨2,by decide⟩=(1+t)⁻¹ := by rw [spec]; rfl
  refine ⟨X,?_⟩
  intro I hI
  rw [positive_gram_projectionLoss_eq X pos I,gram,tail,eig]
  apply lt_of_le_of_lt _ (h I hI)
  have eq : 3*(4/(1+t))-c*(4/(1+t)-(1+t)⁻¹)=(12-3*c)/(1+t) := by
    field_simp [show 1+t≠0 by linarith]
    <;> ring
  exact eq.le

/-- The full numbered CSS statement, including uniform sharpness of its
coefficient, on the actual orthogonal-projection error and data spectrum. -/
theorem refined_css_with_sharp_coefficient :
    (∀ (m n k : ℕ) (X : RMat m n) (hk : 2≤k) (hkn : k<n),
      ∃ I : Finset (Fin n), I.card=k ∧
        projectionLoss X I ≤ ((k:ℝ)+1)*dataTail X k -
          2/3*(dataTail X k-dataEigenvalues X ⟨k,hkn⟩)) ∧
    ∀ c : ℝ, 2/3<c →
      ∃ X : Square 6, ∀ I : Finset (Fin 6), I.card=2 →
        3*dataTail X 2-c*(dataTail X 2-dataEigenvalues X ⟨2,by decide⟩) <
          projectionLoss X I := by
  exact ⟨fun _ _ _ X hk hkn => refined_css_projection_bound X hk hkn,
    fun _ hc => css_uniform_coefficient_sharp hc⟩

#print axioms refined_css_with_sharp_coefficient
end VolumePaper.CSSEnd
