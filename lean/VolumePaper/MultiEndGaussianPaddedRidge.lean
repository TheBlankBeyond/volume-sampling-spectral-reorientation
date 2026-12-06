import VolumePaper.MultiEndGaussianRobustRidge
import VolumePaper.PairEndInverse

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

private noncomputable def groupKernelRows {N t v : ℕ} (U : RMat N t) (V : RMat t v) (D : Finset (Fin N)) :
    RMat D.card v := U.submatrix (fun i => (D.equivFin.symm i).val) id*V

private theorem groupKernelEntry {N t v : ℕ} (U : RMat N t) (V : RMat t v) (D : Finset (Fin N))
    (i j : Fin v) :
    ((groupKernelRows U V D)ᵀ*groupKernelRows U V D) i j=
      ∑a∈D,(U*V) a i*(U*V) a j := by
  change (∑a : Fin D.card,(U*V) (D.equivFin.symm a).val i*(U*V) (D.equivFin.symm a).val j)=_
  rw [←D.sum_coe_sort (fun a => (U*V) a i*(U*V) a j)]
  exact D.equivFin.symm.sum_comp (fun a : D => (U*V) a.val i*(U*V) a.val j)

/-- Adding previously unused singletons can only decrease ridge loss.
This extends the robust nested frame to undersampled observation sets. -/
theorem gaussian_padded_ridge_frame {t h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*Real.sqrt (2*t:ℕ)≤h) :
    ∃U : RMat (4*t) t,Parseval U ∧ ∀E D : Finset (Fin (4*t)), Disjoint E D → E.card≤t →
      let v := t-E.card
      ∃V : RMat t v,Parseval V ∧ U.submatrix (fun e : E => e.val) id*V=0 ∧
        let M := U.submatrix (fun i => (D.equivFin.symm i).val) id*V
        ∀L η B : ℝ,0<L → 0<η → (L⁻¹ • (1 : Square v)+η⁻¹ • (Mᵀ*M))⁻¹.trace≤B →
        ((t:ℝ)/128*η)*((v:ℝ)-h-B*L⁻¹)≤(7/2:ℝ)*B*((D.card-v:ℕ)+h+B*L⁻¹) := by
  classical
  obtain ⟨U,pu,protect⟩ := gaussian_robust_ridge_frame ht hp size
  refine ⟨U,pu,?_⟩
  intro E D dis et
  let v := t-E.card
  have sub : D⊆Eᶜ := by
    intro i hi
    exact mem_compl.mpr (fun he => disjoint_left.mp dis he hi)
  have room : v≤(Eᶜ).card := by simp [v,card_compl]; omega
  obtain ⟨T,dt,te,tc⟩ := exists_subsuperset_card_eq sub (le_max_left D.card v)
    (max_le (card_le_card sub) room)
  let p : GaussianNestedPair t := ⟨(E,T),
    disjoint_left.mpr (fun i hi ht => mem_compl.mp (te ht) hi),et,by dsimp only; dsimp [v] at tc; omega⟩
  obtain ⟨V,pv,kill,test⟩ := protect p
  refine ⟨V,pv,kill,?_⟩
  dsimp only
  intro L η B lp np budget
  let R (D : Finset (Fin (4*t))) := groupKernelRows U V D
  let G (D : Finset (Fin (4*t))) := (R D)ᵀ*R D
  let A (D : Finset (Fin (4*t))) := L⁻¹ • (1 : Square v)+η⁻¹ • G D
  have pd (D) : (A D).PosDef := (Matrix.PosDef.one.smul (inv_pos.mpr lp)).add_posSemidef
    ((posSemidef_conjTranspose_mul_self (R D)).smul (inv_nonneg.mpr np.le))
  have split : G (T\D)+G D=G T := by
    ext i j
    simp only [G,R,Matrix.add_apply,groupKernelEntry,sum_sdiff dt]
  have gap : (A T-A D).PosSemidef := by
    have pos := (posSemidef_conjTranspose_mul_self (R (T\D))).smul (inv_nonneg.mpr np.le)
    change (η⁻¹ • G (T\D)).PosSemidef at pos
    rw [←add_sub_cancel_right (G (T\D)) (G D),split] at pos
    simpa only [A,add_sub_add_left_eq_sub,smul_sub] using pos
  have ord := PairEnd.trace_inv_antitone (A T) (A D) (pd _) (pd _) gap
  have low := test L η B lp np (ord.trans budget)
  have eq : (T.card:ℝ)-v=((D.card-v:ℕ):ℝ) := by
    have a : v≤T.card := tc.symm ▸ le_max_right _ _
    rw [←Nat.cast_sub a]
    exact_mod_cast (show T.card-v=D.card-v by omega)
  change ((t:ℝ)/128*η)*((v:ℝ)-h-B*L⁻¹)≤(7/2:ℝ)*B*((T.card:ℝ)-v+h+B*L⁻¹) at low
  simpa only [eq] using low

#print axioms gaussian_padded_ridge_frame
end VolumePaper.MultiEnd

