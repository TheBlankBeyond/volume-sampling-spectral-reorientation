import VolumePaper.MultiEndOriginalFlatLayout
import VolumePaper.MultiEndFlatAxisSplit
import VolumePaper.MultiEndFlatWeakCaps
import VolumePaper.MultiEndFlatSelectedBudget
import VolumePaper.MultiEndFlatContrastCovariance

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- Exact physical inverse certificate with aspect-independent weak-noise
price. All cyclic populations and real contrast vectors are chosen here. -/
theorem flat_original_budget {n N k : ℕ} (np : 0<N) (nr : N<n) (kn : k≤n)
    (v : Fin n→ℝ) (vp : ∀j,0<v j) (P : Finset (Fin n)) (fit : P.card≤N)
    (U : RMat N P.card) (pu : Parseval U) {a c S d : ℝ} (ap : 0<a) (cn : 0≤c) (dp : 0<d)
    (weak : ∀i∉P,(v i)⁻¹≤c) (total : (∑i∈Pᶜ,(v i)⁻¹)≤S)
    (pop : a≤(N:ℝ)*(((n-N)/N+1:ℕ):ℝ)) (price : (N:ℝ)*c+2*(S+N*c)≤d) :
    let G := (N:ℝ) • (U*diagonal (fun i=>(v (P.equivFin.symm i).val)⁻¹)*Uᵀ)
    ∃s : ℕ,s≤n-k ∧ ((n-k:ℕ):ℝ)-s≤2*d*(x v k/a) ∧ ∃g : Fin s ↪ Fin N,∀D : ℝ,d≤D →
      (D • (1 : Square s)+G.submatrix g g)⁻¹.trace≤x v k/a := by
  classical
  obtain ⟨axis,q,e,f,head,bridge,counts,pile⟩ := original_flat_layout np nr v vp P fit weak total
  let idx : Fin P.card ↪ Fin N := ⟨fun j=>axis (.inl j),fun _ _ h=>Sum.inl_injective (axis.injective h)⟩
  obtain ⟨O,W,R,ort,wo,_,fr,signals,on,off,flat,limit⟩ := orient_flat_contrast_groups q e f idx U pu
  let tag (i : Fin n) := (e.symm i).1
  let z (i : Fin n) := sqrt (N:ℝ)*sqrt (q (tag i)+1:ℕ)
  let axisV (j : Fin N) := (v (f (.inl j)))⁻¹
  obtain ⟨E,ep,sep,ed,physical⟩ := flat_inverse_components np q e f v vp O ort W R signals on off flat limit
  change diagonal z*(orientation v O)⁻¹*diagonal z=(N:ℝ) • (orientation axisV W).submatrix tag tag+E at physical
  obtain ⟨B,bp,bc,split⟩ := flat_axis_split axis axisV (fun _=>(inv_pos.mpr (vp _)).le) W wo U fr cn bridge
  let G₀ := U*diagonal (fun i=>(v (P.equivFin.symm i).val)⁻¹)*Uᵀ
  have split' : orientation axisV W=G₀+B := by simpa only [G₀,axisV,head] using split
  let G := (N:ℝ) • G₀
  let T := (N:ℝ) • B.submatrix tag tag+E
  have eq : diagonal z*(orientation v O)⁻¹*diagonal z=G.submatrix tag tag+T := by
    rw [physical,split']
    ext i j
    simp [T,G,Matrix.submatrix_apply,mul_add,add_assoc]
  have gp : G.PosSemidef :=
    ((posSemidef_diagonal_iff.mpr (fun i=>(inv_pos.mpr (vp (P.equivFin.symm i).val)).le)).mul_mul_conjTranspose_same U).smul (Nat.cast_nonneg N)
  have ed' (i : Fin n) : E i i≤d-N*c := by
    have hi := ed i
    have pl := pile (tag i)
    change E i i≤2*(N:ℝ)*∑j,(v (f (.inr ⟨tag i,j⟩)))⁻¹ at hi
    linarith only [hi,pl,price]
  have caps := flat_weak_noise_caps tag B E (Nat.cast_nonneg N : 0≤(N:ℝ)) bp bc ep sep ed'
  have exactPrice : (N:ℝ)*c+(d-N*c)=d := by ring
  rw [exactPrice] at caps
  have zpos (i : Fin n) : 0<z i := by dsimp only [z]; positivity
  have scale (i : Fin n) : a≤(z i)^2 := by
    rw [show (z i)^2=(N:ℝ)*(q (tag i)+1:ℕ) by
      dsimp only [z]; rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]]
    apply pop.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    exact_mod_cast Nat.add_le_add_right (counts (tag i)) 1
  exact flat_selected_budget kn v vp O ort tag z zpos G gp T caps.1 eq ap dp scale caps.2.1 caps.2.2

#print axioms flat_original_budget
end VolumePaper.MultiEnd
