import VolumePaper.FixedEndChartScore
import VolumePaper.CSSProjectionLoss
import VolumePaper.MatchedOrbit

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.CSSEnd VolumePaper.PairTail
noncomputable section

def chartColumnEquiv {n k : ℕ} (f : Fin k↪Fin n) : Fin k≃matchedPositions f :=
  Equiv.ofBijective (fun j => ⟨f j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact f.injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i,_,h⟩ := mem_map.mp j.property
      exact ⟨i,Subtype.ext h⟩)

theorem chart_physical_fixed_min {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (wp : ∀ i,0<w i) (O : Square n) (hO : Orthogonal O) (f : Fin k↪Fin n) :
    (∃ D : RMat k n,chartLoss H w O f D=
      residual (orientation (chartSpectrum H w) O) (matchedPositions f)) ∧
    (∀ D : RMat k n,residual (orientation (chartSpectrum H w) O) (matchedPositions f)≤chartLoss H w O f D) := by
  let a := chartSpectrum H w
  let B := diagonal (fun j => Real.sqrt (a j))
  let X := B*Oᵀ
  let J := matchedPositions f
  let e := chartColumnEquiv f
  let L := X.submatrix id (Subtype.val : J→Fin n)
  have ap i : 0<a i := by
    dsimp only [a,chartSpectrum]
    split <;> first | exact wp i | exact inv_pos.mpr (wp i)
  have cov : Xᵀ*X=orientation a O := by
    have db : Bᵀ*B=diagonal a := by
      have f : Bᵀ=B := by
        ext i j
        by_cases h : i=j
        · subst j
          rfl
        · simp [B,h,Ne.symm h]
      rw [f,show B=diagonal (fun j => Real.sqrt (a j)) from rfl,diagonal_mul_diagonal]
      congr 1
      funext j
      rw [←pow_two,Real.sq_sqrt (ap j).le]
    simp only [X,orientation,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Bᵀ B,db]
  have xp : (Xᵀ*X).PosDef := cov ▸ orientation_posDef a ap O hO
  have trace (D : RMat k n) : chartLoss H w O f D=trialLoss X J (D.submatrix e.symm id) := by
    have blocks : L*(D.submatrix e.symm id)=(X.submatrix id f)*D := by
      rw [show X.submatrix id f=L.submatrix id e from rfl]
      simpa [Matrix.submatrix_submatrix] using
        (submatrix_mul_equiv (L.submatrix id e) D (Equiv.refl (Fin n)) e.symm (Equiv.refl (Fin n)))
    have err : X-(X.submatrix id f)*D=B*chartError O f D := by
      have h : X.submatrix id f=B*(Oᵀ.submatrix id f) := by rfl
      rw [h,Matrix.mul_assoc,←Matrix.mul_sub]
      rfl
    unfold trialLoss
    change chartLoss H w O f D= ( (X-L*(D.submatrix e.symm id))ᵀ*
      (X-L*(D.submatrix e.symm id))).trace
    rw [blocks,err]
    simp only [chartLoss,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,
      B,Matrix.diagonal_apply]
    have e₁ (i j : Fin n) :
        (∑ x,(if i=x then Real.sqrt (a i) else 0)*chartError O f D x j)=
          Real.sqrt (a i)*chartError O f D i j := by
      simp [ite_mul]
    simp_rw [e₁]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change a i*(chartError O f D i j)^2=
      (Real.sqrt (a i)*chartError O f D i j)*(Real.sqrt (a i)*chartError O f D i j)
    have sq := Real.sq_sqrt (ap i).le
    nlinarith only [sq,congrArg (fun z : ℝ => z*(chartError O f D i j)^2) sq]
  obtain ⟨D,dmin,dother⟩ := projection_loss_isLeast X J
  have dr := positive_gram_projectionLoss_eq X xp J
  rw [cov] at dr
  refine ⟨⟨D.submatrix e id,?_⟩,fun C => ?_⟩
  · rw [trace,submatrix_submatrix]
    have hh : (D.submatrix (e ∘ e.symm) (id ∘ id))=D := by simp
    rw [hh,dmin,dr]
  · rw [trace,←dr]
    exact dother _

theorem chart_physical_fixed_score {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (wp : ∀ i,0<w i) (O : Square n) (hO : Orthogonal O) (Hk : H.card≤k) (kn : k≤n) :
    chartFixedScore (k:=k) H w O=
      sInf {b | ∃ I : Finset (Fin n),I.card=k ∧ b=residual (orientation (chartSpectrum H w) O) I} := by
  let F (I : Finset (Fin n)) := residual (orientation (chartSpectrum H w) O) I
  let S : Set ℝ := {b | ∃ I : Finset (Fin n),I.card=k ∧ b=F I}
  let T := chartCandidateCosts (k:=k) H w O
  have S_bdd : BddBelow S := ((Set.finite_range F).subset
    (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)).bddBelow
  have T_bdd : BddBelow T := chart_costs_bddBelow H w O (fun i => (wp i).le)
  obtain ⟨I,hi⟩ := (powersetCard_nonempty.mpr (by simpa using kn) :
    ((univ : Finset (Fin n)).powersetCard k).Nonempty)
  have sn : S.Nonempty := ⟨_,I,(mem_powersetCard.mp hi).2,rfl⟩
  have tn : T.Nonempty := chart_costs_nonempty H w O hO Hk kn
  have nohard i : i∉chartHard H w := fun h => (wp i).ne' (mem_filter.mp h).2
  change sInf T=sInf S
  apply le_antisymm
  · apply le_csInf sn
    rintro _ ⟨J,HJ,rfl⟩
    let e : Fin k ≃ J := (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans HJ)).symm
    let f : Fin k↪Fin n := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have same : matchedPositions f=J := by
      ext j
      constructor
      · rintro h
        obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact (e i).property
      · intro h
        obtain ⟨i,eq⟩ := e.surjective ⟨j,h⟩
        exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩
    obtain ⟨D,hD⟩ := (chart_physical_fixed_min H w wp O hO f).1
    rw [same] at hD
    apply csInf_le T_bdd
    exact ⟨f,D,fun i hi _ => (nohard i hi).elim,hD.symm⟩
  · apply le_csInf tn
    rintro _ ⟨f,D,_,rfl⟩
    have decr := (chart_physical_fixed_min H w wp O hO f).2 D
    exact (csInf_le S_bdd ⟨matchedPositions f,by simp [matchedPositions],rfl⟩).trans decr

#print axioms chart_physical_fixed_min
#print axioms chart_physical_fixed_score

end
end VolumePaper.FixedEnd
