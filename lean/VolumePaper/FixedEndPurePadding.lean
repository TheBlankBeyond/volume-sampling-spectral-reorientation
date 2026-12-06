import VolumePaper.FixedEndPureDecoder
import VolumePaper.FixedEndSelectedDesign
import VolumePaper.FrameExtension

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- A law with at most n support points can be embedded in n physical
coordinates. A padded row retains a genuine law label and has weight zero. -/
theorem padded_law_orientation {n m r : ℕ} (e : Fin r ↪ Fin n) (mn : m≤n)
    (W : RMat m r) (p : Fin m → ℝ) (hp : Isotropic p W) :
    ∃ (O : Square n) (f : Fin n → Fin m) (α : Fin n → ℝ), Orthogonal O ∧
      (∀ j,0≤α j ∧ α j≤1) ∧ ∀ i j,O i (e j)=Real.sqrt (α i)*W (f i) j := by
  have mp : 0<m := by
    by_contra! h
    have eq : m=0 := by omega
    subst m
    simpa using hp.mass
  let en := Fin.castLEEmb mn
  let f (i : Fin n) : Fin m := if h : i.val<m then ⟨i.val,h⟩ else ⟨0,mp⟩
  let α (i : Fin n) := if i.val<m then p (f i) else 0
  let U : RMat n r := fun i j => Real.sqrt (α i)*W (f i) j
  have fe (i : Fin m) : f (en i)=i := by apply Fin.ext; simp [f,en,i.isLt]
  have ae (i : Fin m) : α (en i)=p i := by simp [α,en,i.isLt,fe,f]
  have weight i : 0≤α i ∧ α i≤1 := by
    dsimp only [α]; split
    · exact ⟨(hp.positive _).le,(single_le_sum (s:=univ) (fun j _ => (hp.positive j).le) (mem_univ _)).trans_eq hp.mass⟩
    · norm_num
  have hU : Parseval U := by
    ext i j
    let z (l : Fin n) := α l*(W (f l) i*W (f l) j)
    have hz : (∑ l,z l)=∑ l,p l*(W l i*W l j) := by
      calc
        _ = ∑ l∈univ.map en,z l := (sum_subset (subset_univ _) (fun l _ hn => by
          have lt : ¬l.val<m := fun h => hn (mem_map.mpr ⟨⟨l.val,h⟩,mem_univ _,Fin.ext rfl⟩)
          simp [z,α,lt])).symm
        _ = _ := by simp [z,ae,fe]
    have q := congrArg (fun M : Square r => M i j) hp.moment
    simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul] at q
    change (∑ l,U l i*U l j)=(1:Square r) i j
    rw [←q,←hz]
    apply sum_congr rfl
    intro l _
    change (Real.sqrt (α l)*W (f l) i)*(Real.sqrt (α l)*W (f l) j)=_
    dsimp only [z]
    nlinarith only [congrArg (fun x : ℝ => x*(W (f l) i*W (f l) j)) (Real.sq_sqrt (weight l).1)]
  obtain ⟨O,ho,frame⟩ := extend_parseval e U hU
  exact ⟨O,f,α,ho,weight,frame⟩

/-- Any decoder on attenuated observations transfers to the original law
word by scaling its columns, with weakly smaller ridge-noise error. -/
theorem attenuated_posterior_cost {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (X Y : Matrix κ ι ℝ)
    (C : Matrix ι κ ℝ) (α : κ → ℝ) (hα : ∀ i,0≤α i ∧ α i≤1)
    (he : ∀ i j,Y i j=Real.sqrt (α i)*X i j) (s : ℝ) (hs : 0≤s) :
    ∃ C' : Matrix ι κ ℝ, (posteriorError A (s • 1) X C').trace≤
      (posteriorError A 0 Y C).trace+s*(C*Cᵀ).trace := by
  let P := diagonal (fun i => Real.sqrt (α i))
  have eq : P*X=Y := by ext i j; rw [he i j]; exact Matrix.diagonal_mul _ _ _ _
  let C' := C*P
  have same : C'*X=C*Y := by rw [←eq,←Matrix.mul_assoc]
  have d : C*Cᵀ-C'*C'ᵀ=C*diagonal (fun i => 1-α i)*Cᵀ := by
    have pp : P*Pᵀ=diagonal α := by
      rw [show Pᵀ=P by simp [P],diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hα i).1
    have diag : diagonal (fun i => 1-α i)=1-diagonal α := by rw [←diagonal_one,←diagonal_sub]
    rw [diag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    simp only [C',transpose_mul,Matrix.mul_assoc,←pp]
  have psd := (posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hα i).2)).mul_mul_conjTranspose_same C
  change (C*diagonal (fun i => 1-α i)*Cᵀ).PosSemidef at psd
  rw [←d] at psd
  have bnd := psd.trace_nonneg
  rw [trace_sub] at bnd
  refine ⟨C',?_⟩
  simp only [posteriorError,same,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,trace_add,
    trace_smul,smul_eq_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  linarith only [mul_nonneg hs bnd]

end
end VolumePaper.FixedEnd
