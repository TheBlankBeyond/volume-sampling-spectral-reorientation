import VolumePaper.FixedEndPileSelection
import VolumePaper.FixedEndEmbedding

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

def pileHeadEmbedding {n r N : ℕ} {d : Fin N → ℕ}
    (f : (Fin N ⊕ (Σ i, Fin (d i))) ≃ Fin n) (idx : Fin r ↪ Fin N) : Fin r ↪ Fin n where
  toFun j := f (.inl (idx j))
  inj' := f.injective.comp (Sum.inl_injective.comp idx.injective)

def pileSelected {n N : ℕ} {d : Fin N → ℕ} (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (I : Finset (Fin n)) (i : Fin N) := univ.filter (fun a : Fin (d i+1) => e ⟨i,a⟩∈I)

def pileFloor {n N : ℕ} {d : Fin N → ℕ} (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (I : Finset (Fin n)) (load : Fin N → ℝ) (b : ℝ) (i : Fin N) : ℝ :=
  let c := (pileSelected e I i).card
  if c=0 then 1 else (load i-((c:ℝ)-1)*b)/c

def activePileRows {n N r : ℕ} {d : Fin N → ℕ} (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (I : Finset (Fin n)) (V : RMat N r) : RMat N r :=
  fun i j => if (pileSelected e I i).Nonempty then V i j else 0

/-- Finite geometric lower comparison for an arbitrary pile decomposition of
the actual prescribed spectrum. One orientation protects *every* physical
subset of size k. The regularized cost drops unused groups, retains all
multiplicities, and uses the original ordered physical head coordinates. -/
theorem physical_protective_orbit_sharp {n N r k : ℕ} (d : Fin N → ℕ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin N ⊕ (Σ i, Fin (d i))) ≃ Fin n)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (hV : Parseval V)
    (ev : Fin n → ℝ) (hv : ∀ j, 0<ev j) (b : ℝ) (hb : 0≤b)
    (hcap : ∀ j∈(matchedPositions (pileHeadEmbedding f idx))ᶜ, ev j≤b)
    (hs : ∀ i, Antitone (fun j : Fin (d i) => ev (f (.inr ⟨i,j⟩))))
    (hload : ∀ i, ((k:ℝ)-1)*b<(∑ j : Fin (d i),ev (f (.inr ⟨i,j⟩)))) :
    ∃ O : Square n, Orthogonal O ∧ ∀ I : Finset (Fin n), I.card=k →
      let hd := pileHeadEmbedding f idx
      let load := fun i => ∑ j : Fin (d i), ev (f (.inr ⟨i,j⟩))
      let G := activePileRows e I V
      let L := diagonal (pileFloor e I load b)
      (∑ j∈(matchedPositions hd)ᶜ, ev j)-(k:ℝ)*b+
        ((diagonal (ev ∘ hd))⁻¹+Gᵀ*L⁻¹*G)⁻¹.trace ≤ Model.residual (orientation ev O) I := by
  let hd := pileHeadEmbedding f idx
  let H := matchedPositions hd
  let u (i) (j : Fin (d i)) := ev (f (.inr ⟨i,j⟩))
  let load i := ∑ j, u i j
  let w j := if j∈H then 0 else ev j
  have notHead i (j : Fin (d i)) : f (.inr ⟨i,j⟩)∉H := by
    intro h
    obtain ⟨a,_,ha⟩ := mem_map.mp h
    exact Sum.inl_ne_inr (f.injective (show f (.inl (idx a))=f (.inr ⟨i,j⟩) from ha))
  have wc i (j : Fin (d i)) : w (f (.inr ⟨i,j⟩))=u i j := if_neg (notHead i j)
  obtain ⟨O,W,P,hO,hW,hP,frame,rowC,rowT,cross,protect⟩ :=
    orient_protective_groups d u (fun i j => hv _) hs hb
      (fun i j => hcap _ (mem_compl.mpr (notHead i j))) e f idx V hV
  refine ⟨O,hO,?_⟩
  intro I hI
  let J := pileSelected e I
  let ell := pileFloor e I load b
  let G := activePileRows e I V
  let S : Matrix I (Fin N) ℝ := fun a i => let z := e.symm a.val
    if z.1=i then P z.1 z.2 0 else 0
  have card i : (J i).card≤k := by
    rw [←hI]
    let inj : J i → I := fun a => ⟨e ⟨i,a.val⟩,(mem_filter.mp a.property).2⟩
    have hi : Function.Injective inj := by
      intro a b h
      have eq := e.injective (congrArg Subtype.val h)
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
    simpa using Fintype.card_le_of_injective inj hi
  have epos i : 0<ell i := by
    dsimp only [ell,pileFloor]
    split_ifs with hz
    · norm_num
    · apply div_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hz)
      have hc : ((J i).card:ℝ)≤k := by exact_mod_cast card i
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right hc 1) hb
      exact sub_pos.mpr (h.trans_lt (hload i))
  have glob := physical_selected_pile_floor d P I ell e f O w
    (fun i => by dsimp [w]; split; exact le_rfl; exact (hv (f (.inl i))).le) rowT cross (by
      intro i
      have eq : (fun j : Fin (d i) => w (f (.inr ⟨i,j⟩)))=u i := funext (wc i)
      rw [eq]
      by_cases hh : (J i).Nonempty
      · simpa [J,ell,pileFloor,load,card_ne_zero.mpr hh] using protect i (J i) hh
      · letI : IsEmpty (J i) := ⟨fun j => hh ⟨j.val,j.property⟩⟩
        change (principal (orientation (Fin.cons 0 (u i)) (P i)) (J i)-
          ell i • vecMulVec (fun a : J i => P i a.val 0) (fun a : J i => P i a.val 0)).PosSemidef
        convert (Matrix.PosSemidef.zero (n := J i) (R := ℝ)) using 1
        ext a; exact isEmptyElim a)
  have hx : O.submatrix (fun a : I => a.val) hd=S*G := by
    ext a j
    obtain ⟨⟨i,c⟩,hz⟩ := e.surjective a.val
    have hj : (J i).Nonempty := ⟨c,mem_filter.mpr ⟨mem_univ _,hz ▸ a.property⟩⟩
    change O a.val (f (.inl (idx j)))=∑ l, S a l*G l j
    simp only [S,←hz,Equiv.symm_apply_apply,rowC,frame,ite_mul,zero_mul,sum_ite_eq,
      mem_univ,if_true]
    simp only [G,activePileRows,if_pos (show (pileSelected e I i).Nonempty from hj)]
    have eq : (⟨i,c⟩ : Σ i, Fin (d i+1))=e.symm a.val := (e.symm_apply_apply _).symm.trans (congrArg e.symm hz)
    exact congrArg (fun z : Σ i, Fin (d i+1) => P z.1 z.2 0*V i j) eq
  simpa only [hI] using physical_embedded_group_lower ev hv O hO hd I hb hcap S G
    (diagonal ell) (posDef_diagonal_iff.mpr epos) hx glob

theorem physical_protective_orbit {n N r k : ℕ} (d : Fin N → ℕ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin N ⊕ (Σ i, Fin (d i))) ≃ Fin n)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (hV : Parseval V)
    (ev : Fin n → ℝ) (hv : ∀ j, 0<ev j) (b : ℝ) (hb : 0≤b)
    (hcap : ∀ j∈(matchedPositions (pileHeadEmbedding f idx))ᶜ, ev j≤b)
    (hs : ∀ i, Antitone (fun j : Fin (d i) => ev (f (.inr ⟨i,j⟩))))
    (hload : ∀ i, (k:ℝ)*b<(∑ j : Fin (d i),ev (f (.inr ⟨i,j⟩)))) :
    ∃ O : Square n, Orthogonal O ∧ ∀ I : Finset (Fin n), I.card=k →
      let hd := pileHeadEmbedding f idx
      let load := fun i => ∑ j : Fin (d i), ev (f (.inr ⟨i,j⟩))
      let G := activePileRows e I V
      let L := diagonal (pileFloor e I load b)
      (∑ j∈(matchedPositions hd)ᶜ, ev j)-(k:ℝ)*b+
        ((diagonal (ev ∘ hd))⁻¹+Gᵀ*L⁻¹*G)⁻¹.trace ≤ Model.residual (orientation ev O) I := by
  apply physical_protective_orbit_sharp d e f idx V hV ev hv b hb hcap hs
  intro i
  exact (mul_le_mul_of_nonneg_right (show (k:ℝ)-1≤k by linarith) hb).trans_lt (hload i)

end
end VolumePaper.FixedEnd
