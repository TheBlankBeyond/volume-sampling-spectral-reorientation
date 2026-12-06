import VolumePaper.MultiEndDirectSelectionRows
import VolumePaper.MultiEndDirectPatternCovariance
import VolumePaper.MultiEndDirectBridgeTrace

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

abbrev DirectAddress (h N : ℕ) := Finset (Fin N) × Finset (Fin N) × (Fin N→Fin h)

def DirectAddress.E (p : DirectAddress h N) := p.1
def DirectAddress.J (p : DirectAddress h N) := p.2.1
def DirectAddress.tag (p : DirectAddress h N) := p.2.2

def DirectAddress.rowMap (p : DirectAddress h N) : Fin p.J.card ↪ Fin N :=
  p.J.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

def DirectAddress.singleRows (p : DirectAddress h N) (F : Fin N→Fin h→Fin b→ℝ) : RMat p.J.card b :=
  fun i k=>F (p.rowMap i) (p.tag (p.rowMap i)) k

def DirectAddress.freeRows (p : DirectAddress h N) (F : Fin N→Fin h→Fin b→ℝ) : RMat (p.E.card*h) b :=
  fun t k=>F (directLabel p.E (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 k

def DirectAddress.single (p : DirectAddress h N) (a : Fin N→Fin h→ℝ) : Fin p.J.card→ℝ :=
  fun i=>a (p.rowMap i) (p.tag (p.rowMap i))

abbrev DirectRoom (h N q₀ : ℕ) := {p : DirectAddress h N // q₀≤p.J.card}
abbrev DirectBridgeRoom (N q₀ : ℕ) := {G : Finset (Fin N) // q₀≤G.card}

theorem direct_address_count (h N q₀ : ℕ) :
    Fintype.card (DirectRoom h N q₀)≤(4*h)^N ∧ Fintype.card (DirectBridgeRoom N q₀)≤2^N := by
  classical
  constructor
  · calc
      _ ≤ Fintype.card (DirectAddress h N) := Fintype.card_subtype_le _
      _ = 2^N*(2^N*h^N) := by simp [DirectAddress,Fintype.card_finset]
      _ = _ := by rw [←mul_pow,←mul_pow];congr 1;ring
  · simpa only [Fintype.card_finset,Fintype.card_fin] using
      (Fintype.card_subtype_le (fun G : Finset (Fin N)=>q₀≤G.card))

/-- The deterministic contrast projection, local variances, and an actual
eigendecomposition, all indexed before the head frame is chosen. -/
structure DirectPacket {h N b : ℕ} (p : DirectAddress h N)
    (F : Fin N→Fin h→Fin b→ℝ) (a : Fin N→Fin h→ℝ) (K A : ℝ) where
  s : ℕ
  W : RMat b s
  pw : Parseval W
  kill : p.freeRows F*W=0
  O : RealOrthogonal p.J.card
  w : Fin p.J.card→ℝ
  wn : ∀i,0≤w i
  cap : ∀i,w i≤K+A
  spec : (p.singleRows F*W)*(p.singleRows F*W)ᵀ+diagonal (p.single a)=O.val*diagonal w*O.valᵀ
  sum_lower : (p.singleRows F*(p.singleRows F)ᵀ).trace+(∑i,p.single a i)-(p.E.card*h:ℕ)*K≤∑i,w i

theorem direct_packet_exists {h N b : ℕ} (p : DirectAddress h N)
    (F : Fin N→Fin h→Fin b→ℝ) (a : Fin N→Fin h→ℝ) (K A : ℝ)
    (ap : ∀g j,0≤a g j) (ak : ∀g j,a g j≤A) (kp : 0≤K)
    (rowCap : (K • (1 : Square p.J.card)-p.singleRows F*(p.singleRows F)ᵀ).PosSemidef)
    (colCap : (K • (1 : Square b)-(p.singleRows F)ᵀ*p.singleRows F).PosSemidef) :
    Nonempty (DirectPacket p F a K A) := by
  obtain ⟨s,W,pw,kill,ps,ub,lower⟩ := direct_pattern_covariance (p.singleRows F) (p.freeRows F)
    (p.single a) (fun i=>ap _ _) kp rowCap colCap (fun i=>ak _ _)
  let D := (p.singleRows F*W)*(p.singleRows F*W)ᵀ+diagonal (p.single a)
  let O : RealOrthogonal p.J.card := ps.isHermitian.eigenvectorUnitary
  let w := ps.isHermitian.eigenvalues
  have equ : D=O.val*diagonal w*O.valᵀ := ps.isHermitian.spectral_theorem
  have tr : D.trace=∑i,w i := by
    rw [equ,trace_mul_comm,←Matrix.mul_assoc,show O.valᵀ*O.val=1 from O.property.1,
      Matrix.one_mul,trace_diagonal]
  exact ⟨⟨s,W,pw,kill,O,w,ps.eigenvalues_nonneg,eigenvalues_le_of_scalar_cap D ps _ ub,
    equ,tr ▸ lower⟩⟩

def DirectRows.address {α : Type*} [Fintype α] {A : Finset α} {N d : ℕ} {src : α→Fin N}
    (P : DirectRows A src) (tag : α→Fin (d+1)) : DirectAddress (d+1) N :=
  (P.E,P.J,fun g=>if hg:g∈P.J then tag (P.obs (P.J.equivFin ⟨g,hg⟩)) else 0)

theorem DirectRows.address_tag {α : Type*} [Fintype α] {A : Finset α} {N d : ℕ} {src : α→Fin N}
    (P : DirectRows A src) (tag : α→Fin (d+1)) (i : Fin P.J.card) :
    (P.address tag).tag (directLabel P.J i)=tag (P.obs i) := by
  simp [DirectRows.address,DirectAddress.tag,directLabel,(P.J.equivFin.symm i).property]

end
end VolumePaper.MultiEnd

