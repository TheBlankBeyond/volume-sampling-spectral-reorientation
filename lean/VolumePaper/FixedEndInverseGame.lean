import VolumePaper.FixedEndInverseRidge
import VolumePaper.FixedEndRealGame
import VolumePaper.FixedEndSupportGames

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

def inverseGame {r : ℕ} (k : ℕ) (s : ℝ) (B : Square r) : ℝ :=
  (supportGame (fun X : RMat k r => (inverseRidge s B X:EReal)) Set.univ).toReal

theorem inverse_game_real {r k : ℕ} (s : ℝ) (hs : 0<s) (B : Square r) :
    (inverseGame k s B:EReal)=supportGame (fun X : RMat k r => (inverseRidge s B X:EReal)) Set.univ := by
  let G := supportGame (fun X : RMat k r => (inverseRidge s B X:EReal)) Set.univ
  have bounds (X : RMat k r) : 0 ≤ inverseRidge s B X ∧ inverseRidge s B X≤k/s := by
    let Y := X*B
    let M := s • (1 : Square k)+Y*Yᵀ
    have pd : (s • (1 : Square k)).PosDef := Matrix.PosDef.one.smul hs
    have ps := Matrix.posSemidef_self_mul_conjTranspose Y
    have mp : M.PosDef := pd.add_posSemidef ps
    refine ⟨mp.inv.posSemidef.trace_nonneg,?_⟩
    have h := PairEnd.trace_inv_antitone M (s • (1 : Square k)) mp pd (by simpa [M] using ps)
    rw [inv_smul_real _ hs.ne' (by simp),inv_one,trace_smul,trace_one,smul_eq_mul,Fintype.card_fin] at h
    simpa only [div_eq_inv_mul] using h
  obtain ⟨_,m,p,W,hp,rfl⟩ := designValues_nonempty r
  have lower : (0:EReal)≤G :=
    (le_iInf (fun f : Fin k → Fin m => EReal.coe_nonneg.mpr (bounds (W.submatrix f id)).1)).trans
      (le_sSup ⟨m,p,W,Set.mem_univ _,hp,rfl⟩)
  have upper : G≤((k/s:ℝ):EReal) := by
    apply sSup_le
    rintro z ⟨d,q,V,_,iso,rfl⟩
    have hd : 0<d := by
      by_contra h
      have q := iso.mass
      have eq : d=0 := by omega
      subst d
      simp at q
    let f := fun _ : Fin k => (⟨0,hd⟩ : Fin d)
    exact (iInf_le _ f).trans (EReal.coe_le_coe_iff.mpr (bounds (V.submatrix f id)).2)
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) upper)
    (ne_bot_of_le_ne_bot (by norm_num : (0:EReal)≠⊥) lower)

theorem inverse_game_word {r k m : ℕ} (s : ℝ) (hs : 0<s) (B : Square r)
    (p : Fin m → ℝ) (W : RMat m r) (hp : Isotropic p W)
    (C : ℝ) (hc : inverseGame k s B<C) :
    ∃ f : Fin k → Fin m,inverseRidge s B (W.submatrix f id)<C := by
  have l : (⨅ f : Fin k → Fin m, (inverseRidge s B (W.submatrix f id):EReal))≤
      supportGame (fun X : RMat k r => (inverseRidge s B X:EReal)) Set.univ :=
    le_sSup ⟨m,p,W,Set.mem_univ _,hp,rfl⟩
  rw [←inverse_game_real s hs] at l
  obtain ⟨f,hf⟩ := iInf_lt_iff.mp (l.trans_lt (EReal.coe_lt_coe_iff.mpr hc))
  exact ⟨f,EReal.coe_lt_coe_iff.mp hf⟩

end
end VolumePaper.FixedEnd

