import VolumePaper.FixedEndDraws
import VolumePaper.FixedEndEvent

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

/-- A scalar spectral ceiling for a normalized k-row noise matrix. The
slightly looser coefficient kδ suffices for the vanishing-noise limit. -/
theorem normalized_noise_ceiling {k : ℕ} (M : Square k) (hs : M.IsHermitian)
    (hd : ∀ i, M i i ≤ 1) {δ : ℝ} (hδ : 0≤δ) (ho : ∀ i j, i≠j → |M i j|≤δ) :
    ((1+(k:ℝ)*δ) • (1 : Square k)-M).PosSemidef := by
  let c := 1+(k:ℝ)*δ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact ((Matrix.isHermitian_one : (1 : Square k).IsHermitian).smul
      (show IsSelfAdjoint (1+(k:ℝ)*δ) by apply IsSelfAdjoint.of_nonneg; positivity)).sub hs
  intro x
  have term (i j) : x i*(M i j*x j) ≤
      (if j=i then (x i)^2 else 0) + δ/2*((x i)^2+(x j)^2) := by
    by_cases h : i=j
    · subst j
      simp only [ite_true]
      have H := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i))
      nlinarith only [H,mul_nonneg hδ (sq_nonneg (x i))]
    · rw [if_neg (Ne.symm h)]
      have hab := (le_abs_self (x i*(M i j*x j))).trans_eq
        (by simp only [abs_mul] : |x i*(M i j*x j)|=|x i| * (|M i j| * |x j|))
      have up := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (ho i j h) (abs_nonneg (x j))) (abs_nonneg (x i))
      have sq := mul_nonneg hδ (sq_nonneg (|x i|-|x j|))
      rw [sub_sq,sq_abs,sq_abs] at sq
      nlinarith only [hab.trans up,sq]
  have sumB := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => term i j))
  have bsum :
      (∑ i, ∑ j, ((if j=i then (x i)^2 else 0) + δ/2*((x i)^2+(x j)^2))) =
      c*(∑ i, (x i)^2) := by
    simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true,mul_add,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    dsimp only [c]
    ring
  rw [bsum] at sumB
  change 0 ≤ x ⬝ᵥ ((c • (1 : Square k)-M)*ᵥ x)
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,sub_nonneg]
  simpa only [dotProduct,Matrix.mulVec,mul_sum,smul_eq_mul,← pow_two] using sumB

/-- A physical word with small normalized off-diagonal noise produces an
exact-cardinality selection satisfying the regularized design bound. -/
theorem physical_quiet_word {n r k : ℕ} (hk : k≤n)
    {K T : Square n} (hK : K.PosDef) (U : RMat n r) (A : Square r) (hA : A.PosDef)
    (hdec : K=U*A*Uᵀ+T) (hU : Parseval U) (hT : Tᵀ=T) (hTU : T*U=0)
    (t : Fin n → ℝ) (ht : ∀ i, 0<t i) (hdiag : ∀ i, T i i ≤ t i)
    (f : Fin k → Fin n) {δ : ℝ} (hδ : 0<δ)
    (hs : ∀ i j, i≠j → (T (f i) (f j))^2/(t (f i)*t (f j))<δ^2) :
    ∃ I : Finset (Fin n), I.card=k ∧ (∀ j, f j∈I) ∧
      residual K I ≤ T.trace+
        (A⁻¹+(U.submatrix f id)ᵀ*
          (Matrix.diagonal (fun i => (1+(k:ℝ)*δ)*t (f i)))⁻¹*U.submatrix f id)⁻¹.trace := by
  let d := fun i => Real.sqrt (t (f i))
  let D := diagonal d
  let W := diagonal (fun i => (d i)⁻¹)
  let Z := T.submatrix f f
  let M := W*Z*W
  let c := 1+(k:ℝ)*δ
  have hd (i) : 0<d i := Real.sqrt_pos.mpr (ht _)
  have hd2 (i) : d i^2=t (f i) := Real.sq_sqrt (ht _).le
  have hM (i j) : M i j= Z i j/(d i*d j) := by
    simp [M,W,Matrix.diagonal_mul,Matrix.mul_diagonal,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have ds : Dᵀ=D := diagonal_transpose _
  have ws : Wᵀ=W := diagonal_transpose _
  have zs : Zᵀ=Z := by rw [show Z=T.submatrix f f from rfl,transpose_submatrix,hT]
  have ms : M.IsHermitian := by
    change (W*Z*W)ᵀ=W*Z*W
    rw [transpose_mul,transpose_mul,ws,zs,Matrix.mul_assoc]
  have hdiagM (i) : M i i≤1 := by
    rw [hM,← pow_two,hd2]
    exact (div_le_one (ht _)).mpr (hdiag _)
  have off (i j) (hij : i≠j) : |M i j|≤δ := by
    have h := hs i j hij
    apply (sq_le_sq₀ (abs_nonneg _) hδ.le).mp
    rw [sq_abs,hM,div_pow,mul_pow,hd2,hd2]
    exact h.le
  have major := (normalized_noise_ceiling M ms hdiagM hδ.le off).mul_mul_conjTranspose_same D
  have cancelDW : D*W=1 := by
    rw [show D=diagonal d from rfl,show W=diagonal (fun i => (d i)⁻¹) from rfl,diagonal_mul_diagonal]
    simp [fun i => mul_inv_cancel₀ (hd i).ne']
  have cancelWD : W*D=1 := mul_eq_one_comm.mp cancelDW
  change (D*(c • (1 : Square k)-M)*Dᵀ).PosSemidef at major
  rw [ds,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at major
  have idZ : D*M*D=Z := by
    dsimp only [M]
    rw [← Matrix.mul_assoc D,← Matrix.mul_assoc D,cancelDW,Matrix.one_mul,
      Matrix.mul_assoc,cancelWD,Matrix.mul_one]
  have idD : c • (D*D) = diagonal (fun i => c*t (f i)) := by
    dsimp only [D]
    rw [diagonal_mul_diagonal,← diagonal_smul]
    congr 1
    funext i
    change c*(d i*d i)=_
    rw [← pow_two,hd2]
  rw [idZ,idD] at major
  apply repeated_physical_spike_upper hk hK U A hA hdec hU hT hTU f _ _ major
  apply posDef_diagonal_iff.mpr
  intro i
  exact mul_pos (by dsimp only [c]; positivity) (ht _)

/-- A finite upper comparison for any specified good event on tuples of
physical labels. Event mass times the error threshold dominates the full
pair second moment. The resulting selection has exactly k distinct labels. -/
theorem physical_good_event {n r k : ℕ} (hk : k≤n)
    {K T : Square n} (hK : K.PosDef) (U : RMat n r) (A : Square r) (hA : A.PosDef)
    (hdec : K=U*A*Uᵀ+T) (hU : Parseval U) (hT : Tᵀ=T) (hTU : T*U=0)
    (t p : Fin n → ℝ) (ht : ∀ i, 0<t i) (hdiag : ∀ i, T i i ≤ t i)
    (hp : ∀ i, 0≤p i) (hm : ∑ i, p i=1)
    (E : Finset (Fin k → Fin n)) {δ : ℝ} (hδ : 0<δ)
    (hprob : ((univ.filter (fun z : Fin k × Fin k => z.1≠z.2)).card:ℝ)*
        (∑ i, ∑ j, p i*p j*((T i j)^2/(t i*t j))) <
      (∑ f ∈ E, ∏ l, p (f l))*δ^2) :
    ∃ f ∈ E, ∃ I : Finset (Fin n), I.card=k ∧ (∀ j, f j∈I) ∧
      residual K I ≤ T.trace+
        (A⁻¹+(U.submatrix f id)ᵀ*
          (Matrix.diagonal (fun i => (1+(k:ℝ)*δ)*t (f i)))⁻¹*U.submatrix f id)⁻¹.trace := by
  let P := univ.filter (fun z : Fin k × Fin k => z.1≠z.2)
  obtain ⟨f,hf,hs⟩ := select_word_in_event p hp hm
    (fun i j => (T i j)^2/(t i*t j)) (fun i j => div_nonneg (sq_nonneg _) (mul_pos (ht i) (ht j)).le)
    E P (fun _ h => (mem_filter.mp h).2) (δ^2) hprob
  exact ⟨f,hf,physical_quiet_word hk hK U A hA hdec hU hT hTU t ht hdiag f hδ
    (fun i j hij => hs (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩))⟩

end
end VolumePaper.FixedEnd
