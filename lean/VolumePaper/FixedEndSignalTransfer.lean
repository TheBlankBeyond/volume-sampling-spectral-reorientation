import VolumePaper.FixedEndSignalBound
import VolumePaper.FixedEndTransfer

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- The finite uniform signal-transfer inequality (*) in Theorem 11.1.
The only restriction on the prescribed diffuse eigenvalues is their
individual upper bound and normalized sum one. -/
theorem finite_signal_transfer {n r k : ℕ} (hr : 0<r) (hrn : r≤n) (hk : k≤n)
    (hdn : (r+1).choose 2≤n) (v : Fin n → ℝ) (hv : ∀ j,0<v j) (hs : Antitone v)
    (b t : ℝ) (hb : 0≤b) (ht : 0<t)
    (cap : ∀ j∈(matchedPositions (Fin.castLEEmb hrn))ᶜ,v j≤b)
    (mass : ∑ j∈(matchedPositions (Fin.castLEEmb hrn))ᶜ,v j=1)
    (hfirst : ((r+1).choose 2:ℝ)*t<1)
    (hsecond : ((r+1).choose 2:ℝ)*b+(k:ℝ)*b/t<1) :
    let D := diagonal (fun j => (v (Fin.castLEEmb hrn j))⁻¹)
    let d : ℝ := (r+1).choose 2
    1-(k:ℝ)*b+(1-d*t)*(1-d*b-(k:ℝ)*b/t)*(extendedDesign k D).toReal≤x v k := by
  let prior j := (v (Fin.castLEEmb hrn j))⁻¹
  let D := diagonal prior
  let d : ℝ := (r+1).choose 2
  let c := (1-d*t)*(1-d*b-(k:ℝ)*b/t)
  let G := (extendedDesign k D).toReal
  change 1-(k:ℝ)*b+c*G≤x v k
  have priorPos j : 0<prior j := inv_pos.mpr (hv _)
  have hd : D.PosDef := posDef_diagonal_iff.mpr priorPos
  obtain ⟨R,hR⟩ := extended_design_finite (k:=k) hr prior (fun j => (priorPos j).le)
    (by simp [fun j => (priorPos j).ne'])
  have real : (G:EReal)=extendedDesign k D := extended_design_real_of_bound D hR
  have cp : 0<c := mul_pos (sub_pos.mpr hfirst) (by dsimp only [d]; linarith)
  by_contra! bad
  let L := (x v k-(1-(k:ℝ)*b))/c
  have lowG : L<G := (div_lt_iff₀ cp).mpr (by linarith [mul_comm G c])
  obtain ⟨C,lc,cg⟩ := exists_between lowG
  have cG : (C:EReal)<extendedDesign k D := by rw [←real]; exact EReal.coe_lt_coe cg
  rw [direct_support_game hr D] at cG
  obtain ⟨z,⟨m,p,W,hm,iso,rfl⟩,witness⟩ := lt_sSup_iff.mp cG
  have md : m≤(r+1).choose 2 := hm
  have mdreal : (m:ℝ)≤d := by dsimp [d]; exact_mod_cast md
  have mn := md.trans hdn
  have rm := support_dimension p W iso
  let q j := (1-(m:ℝ)*t)*p j+t
  have qp (j) : 0≤q j := add_nonneg (mul_nonneg
    (by linarith [mul_le_mul_of_nonneg_right mdreal ht.le] : 0≤1-(m:ℝ)*t) (iso.positive j).le) ht.le
  have qm : ∑ j,q j=1 := by
    simp only [q,sum_add_distrib,←mul_sum,iso.mass,mul_one,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  obtain ⟨sizes,f,head,order,_,loads⟩ := pack_initial_spectrum_refined rm mn v hv hs q qp qm b hb cap mass
  let idx := Fin.castLEEmb rm
  let e := (VolumePaper.MultiEnd.pileAxes sizes).symm.trans f
  let load j := ∑ i : Fin (sizes j),v (f (.inr ⟨j,i⟩))
  obtain ⟨_,c1,precision⟩ := signal_pile_precision p iso.positive d t b mdreal ht hb hfirst hsecond load loads
  let V : RMat m r := fun j a => Real.sqrt (p j)*W j a
  have cap' (j) (hj : j∈(matchedPositions (pileHeadEmbedding f idx))ᶜ) : v j≤b := by
    rw [head] at hj; exact cap j hj
  have room j : ((k:ℝ)-1)*b<load j := sub_pos.mp (precision j k le_rfl).1
  obtain ⟨O,ho,obs⟩ := physical_protective_orbit_sharp sizes e f idx V
    (law_signal_parseval W p iso) v hv b hb cap' order room
  have hmat : (diagonal (v ∘ pileHeadEmbedding f idx))⁻¹=D := by
    apply Matrix.inv_eq_right_inv
    rw [head,show D=diagonal prior from rfl,diagonal_mul_diagonal,←diagonal_one]
    congr 1; funext j
    exact mul_inv_cancel₀ (hv _).ne'
  have xfloor : 1-(k:ℝ)*b+c*C≤x v k := by
    apply x_lower_of_orientation hk v hv O ho
    intro I hI
    obtain ⟨w,hw⟩ := selected_pile_word e I hI
    let nc (j : Fin m) : ℝ := wordCount w j
    let g j := p j*nc j/(load j-(nc j-1)*b)
    have cw j : wordCount w j≤k := (card_le_univ _).trans_eq (Fintype.card_fin k)
    have ok j := precision j _ (cw j)
    have gn j : 0≤g j := div_nonneg (mul_nonneg (iso.positive j).le (Nat.cast_nonneg _)) (ok j).1.le
    have inf := signal_trace_scale D hd W g nc gn c cp c1 (fun j => (ok j).2)
    have ww := witness.trans_le (iInf_le _ w)
    let X := W.submatrix w id
    have pd : (D+Xᵀ*X).PosDef := hd.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)
    change (C:EReal)<(if (D+Xᵀ*X).PosDef then ((D+Xᵀ*X)⁻¹.trace:EReal) else ⊤) at ww
    rw [if_pos pd,EReal.coe_lt_coe_iff] at ww
    change C<(D+(W.submatrix w id)ᵀ*W.submatrix w id)⁻¹.trace at ww
    rw [word_count_gram] at ww
    have vinfo := selected_pile_information e I w hw W p load iso.positive b (fun j => (ok j).1)
    have floor := obs I hI
    change (∑ j∈(matchedPositions (pileHeadEmbedding f idx))ᶜ,v j)-(k:ℝ)*b+
      ((diagonal (v ∘ pileHeadEmbedding f idx))⁻¹+
        (activePileRows e I V)ᵀ*(diagonal (pileFloor e I load b))⁻¹*activePileRows e I V)⁻¹.trace≤_ at floor
    rw [vinfo,hmat,head,mass] at floor
    change 1-(k:ℝ)*b+(D+Wᵀ*diagonal g*W)⁻¹.trace≤_ at floor
    exact (add_le_add_right ((mul_le_mul_of_nonneg_left ww.le cp.le).trans inf) _).trans floor
  have wrong := (div_lt_iff₀ cp).mp lc
  linarith [mul_comm C c]

end
end VolumePaper.FixedEnd
