import VolumePaper.FixedEndEffectivePolynomials

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- A strict upper cut has a uniform intermediate threshold. This finite
formula uses just one universal real matrix and finitely many row selections. -/
private theorem finite_value_upper_cut {n r k : ℕ} (rn : r≤n) (kn : k≤n)
    (F : RMat k r → ℝ) (B : ℝ) (bounds : ∀ X,0≤F X ∧ F X≤B) (c : ℝ) :
    finiteVirtualValue n F<c ↔ ∃ z<c,∀ V : RMat n r,Vᵀ*V=(n:ℝ) • (1 : Square r) →
      ∃ e : Fin k ↪ Fin n,F (V.submatrix e id)<z := by
  let S := {z : ℝ | ∃ V : RMat n r,Vᵀ*V=(n:ℝ) • (1 : Square r) ∧
    ∀ e : Fin k ↪ Fin n,z≤F (V.submatrix e id)}
  have non : S.Nonempty := by
    obtain ⟨V,hV⟩ := normalized_frame_exists rn
    exact ⟨0,V,hV,fun _ => (bounds _).1⟩
  have bd : BddAbove S := by
    refine ⟨B,?_⟩
    rintro x ⟨V,hV,sc⟩
    exact (sc (Fin.castLEEmb kn)).trans (bounds _).2
  change sSup S<c↔_
  constructor
  · intro h
    obtain ⟨z,Gz,zc⟩ := exists_between h
    refine ⟨z,zc,fun V hv => ?_⟩
    by_contra bad
    push Not at bad
    exact Gz.not_ge (le_csSup bd ⟨V,hv,bad⟩)
  · rintro ⟨z,zc,all⟩
    apply lt_of_le_of_lt _ zc
    apply csSup_le non
    rintro x ⟨V,hv,sc⟩
    obtain ⟨e,low⟩ := all V hv
    exact (sc e).trans low.le

private theorem ordinary_value_upper_cut {r k : ℕ} (F : RMat k r → ℝ) (d : ℕ)
    (G : ℝ) (hG : (G:EReal)=supportGame (fun X => (F X:EReal)) (Set.Iic d)) (c : ℝ) :
    G<c ↔ ∃ z<c,∀ (m : ℕ),m≤d → ∀ (p : Fin m → ℝ) (V : RMat m r),
      Isotropic p V → ∃ f : Fin k → Fin m,F (V.submatrix f id)<z := by
  constructor
  · intro h
    obtain ⟨z,Gz,zc⟩ := exists_between h
    refine ⟨z,zc,fun m size p V iso => ?_⟩
    have le : (⨅ f : Fin k → Fin m,(F (V.submatrix f id):EReal))≤(G:EReal) := by
      rw [hG]
      exact le_sSup ⟨m,p,V,size,iso,rfl⟩
    obtain ⟨f,low⟩ := iInf_lt_iff.mp (le.trans_lt (EReal.coe_lt_coe_iff.mpr Gz))
    exact ⟨f,EReal.coe_lt_coe_iff.mp low⟩
  · rintro ⟨z,zc,all⟩
    apply lt_of_le_of_lt _ zc
    apply EReal.coe_le_coe_iff.mp
    rw [hG]
    apply sSup_le
    rintro y ⟨m,p,V,size,iso,rfl⟩
    obtain ⟨f,low⟩ := all m size p V iso
    exact (iInf_le _ f).trans (EReal.coe_le_coe_iff.mpr low.le)

def frameTrialCut {r k : ℕ} (n : ℕ) (s : ℝ) (P : Square r) (c : ℝ)
    (score : (Fin k → Fin n) → TrialPolynomial n r) : Prop :=
  ∃ z<c,∀ V : RMat n r,
    let ev := trialEvaluation z s P V (fun _ => 0)
    (∀ a b,ev (framePolynomial n r a b)=0) → ∃ f : Fin k ↪ Fin n,0<ev (score f)

def boundedLawTrialCut {r k : ℕ} (d : ℕ) (s : ℝ) (P : Square r) (c : ℝ)
    (score : ∀ m,(Fin k → Fin m) → TrialPolynomial m r) : Prop :=
  ∃ z<c,∀ m : Fin (d+1),∀ (p : Fin m.val → ℝ) (V : RMat m.val r),
    let ev := trialEvaluation z s P V p
    ((∀ i,0<ev (X (.probability i))) ∧ ev (∑ i : Fin m.val,X (.probability i))=1 ∧
      ∀ a b,ev (isotropyPolynomial m.val r a b)=0) → ∃ f : Fin k → Fin m.val,0<ev (score m.val f)

private theorem frame_cut {n r k : ℕ} (rn : r≤n) (kn : k≤n) (s : ℝ) (P : Square r)
    (F : RMat k r → ℝ) (cap : ℝ) (bounds : ∀ X,0≤F X ∧ F X≤cap) (c : ℝ)
    (score : (Fin k → Fin n) → TrialPolynomial n r)
    (ev : ∀ z V p f, 0<trialEvaluation z s P V p (score f) ↔ F (V.submatrix f id)<z) :
    finiteVirtualValue n F<c ↔ frameTrialCut n s P c score := by
  rw [finite_value_upper_cut rn kn F cap bounds]
  simp only [frameTrialCut,←frame_polynomial_iff,ev]

private theorem law_cut {r k : ℕ} (d : ℕ) (s : ℝ) (P : Square r)
    (F : RMat k r → ℝ) (G : ℝ) (hG : (G:EReal)=supportGame (fun X => (F X:EReal)) (Set.Iic d))
    (c : ℝ) (score : ∀ m,(Fin k → Fin m) → TrialPolynomial m r)
    (ev : ∀ m z V p f, 0<trialEvaluation z s P V p (score m f) ↔ F (V.submatrix f id)<z) :
    G<c ↔ boundedLawTrialCut d s P c score := by
  rw [ordinary_value_upper_cut F d G hG]
  simp only [boundedLawTrialCut,←isotropic_polynomial_iff,ev]
  constructor
  · rintro ⟨z,zp,h⟩
    exact ⟨z,zp,fun m => h m.val (by omega)⟩
  · rintro ⟨z,zp,h⟩
    exact ⟨z,zp,fun m le => h ⟨m,by omega⟩⟩

theorem finite_game_polynomial_cuts {n r k : ℕ} (rn : r≤n) (kn : k≤n)
    (D B : Square r) (pd : D.PosDef) (s : ℝ) (hs : 0<s) (c : ℝ) :
    (finiteVirtualValue n (directRidge (k:=k) D)<c ↔ frameTrialCut (k:=k) n s D c directScorePolynomial) ∧
    (finiteVirtualValue n (inverseRidge (k:=k) s B)<c ↔ frameTrialCut (k:=k) n s B c inverseScorePolynomial) := by
  constructor
  · exact frame_cut rn kn s D _ D⁻¹.trace (direct_ridge_bounds D pd) c _ (fun z V p f =>
      direct_score_polynomial_iff z s D pd V p f)
  · apply frame_cut rn kn s B _ ((k:ℝ)/s) _ c _ (fun z V p f => inverse_score_polynomial_iff z s hs B V p f)
    intro X
    let Y := X*B
    let R := s • (1 : Square k)
    have p : R.PosDef := Matrix.PosDef.one.smul hs
    have g := Matrix.posSemidef_self_mul_conjTranspose Y
    have q : (R+Y*Yᵀ).PosDef := p.add_posSemidef g
    have h := PairEnd.trace_inv_antitone (R+Y*Yᵀ) R q p (by simpa using g)
    rw [show R=s • (1 : Square k) from rfl,inv_smul_real _ hs.ne' (by simp),inv_one,trace_smul,
      trace_one,Fintype.card_fin,smul_eq_mul] at h
    exact ⟨q.inv.posSemidef.trace_nonneg,by simpa only [inverseRidge,Y,div_eq_inv_mul] using h⟩

theorem ordinary_game_polynomial_cuts {r k : ℕ} (hr : 0<r)
    (D B : Square r) (pd : D.PosDef) (s : ℝ) (hs : 0<s) (c : ℝ) :
    ((extendedDesign k D).toReal<c ↔ boundedLawTrialCut ((r+1).choose 2) s D c
      (fun _ => directScorePolynomial (k:=k))) ∧
    (inverseGame k s B<c ↔ boundedLawTrialCut ((r+1).choose 2+1) s B c
      (fun _ => inverseScorePolynomial (k:=k))) := by
  constructor
  · apply law_cut _ s D (directRidge D) _ _ c _ (fun m z V p f => direct_score_polynomial_iff z s D pd V p f)
    rw [direct_positive_game_real D pd,direct_support_game hr D]
    congr 1
    funext X
    have h : (D+Xᵀ*X).PosDef := pd.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)
    simp only [if_pos h,directRidge]
  · apply law_cut _ s B (inverseRidge s B) _ _ c _ (fun m z V p f => inverse_score_polynomial_iff z s hs B V p f)
    rw [inverse_game_real s hs,inverse_support_game hr]

end
end VolumePaper.FixedEnd

