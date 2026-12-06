import VolumePaper.GrowingHeadScoreSums

namespace VolumePaper.ExpansionSpectralMean
open Matrix Finset VolumePaper.Model
noncomputable section

/-- Trace of the square of the inverse of an arbitrary positive real
matrix after shifting its spectrum by a scalar. -/
theorem squared_shift_trace {d : ℕ} (C : Square d) (hC : C.IsHermitian) (s : ℝ)
    (h : ∀ i, s+hC.eigenvalues i≠0) :
    let D := s • (1 : Square d)+C
    (D⁻¹*D⁻¹).trace=∑ i,(s+hC.eigenvalues i)⁻¹^2 := by
  let E := Unitary.conjStarAlgAut ℝ _ hC.eigenvectorUnitary
  let v (i : Fin d) := s+hC.eigenvalues i
  have hdiag : C=E (diagonal hC.eigenvalues) := by
    simpa [E,Function.comp_def] using hC.spectral_theorem
  have shift : s • (1 : Square d)+C=E (diagonal v) := by
    have e : diagonal v=s • (1 : Square d)+diagonal hC.eigenvalues := by
      ext i j
      by_cases hi : i=j <;> simp [v,hi]
    rw [e,map_add,map_smul,map_one,←hdiag]
  have inv : (E (diagonal v))⁻¹=E (diagonal (fun i => (v i)⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [←map_mul,diagonal_mul_diagonal]
    have e : (fun i => v i*(v i)⁻¹)=(fun _ : Fin d => (1:ℝ)) := by
      funext i
      exact mul_inv_cancel₀ (h i)
    rw [e,diagonal_one,map_one]
  dsimp only
  rw [shift,inv,←map_mul,diagonal_mul_diagonal]
  change ((hC.eigenvectorUnitary : Square d)*diagonal _*(star (hC.eigenvectorUnitary : Square d))).trace=_
  rw [trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal]
  simp [v,pow_two]

/-- The head's move by one is feasible and supplies the trace lower
bound required by the common weighted row selection. -/
theorem head_lower_shift {d : ℕ} (hd : 0<d) (C : Square d) (hC : C.PosDef)
    (s : ℝ) (hs : C⁻¹.trace≤s) (hs1 : s<1) :
    let D := C-1
    let φ := D⁻¹.trace-C⁻¹.trace
    D.PosDef ∧ 0<φ ∧ 1-s≤(D⁻¹*D⁻¹).trace/φ-D⁻¹.trace := by
  let a := hC.isHermitian.eigenvalues
  let x (i : Fin d) := (a i)⁻¹
  let y (i : Fin d) := (a i-1)⁻¹
  have ap i : 0<a i := hC.eigenvalues_pos i
  have traceC : C⁻¹.trace=∑ i,x i := by
    simpa [x,a] using ProjectorLimit.trace_resolvent hC.isHermitian 0
      (fun i => by simpa using (ap i).ne')
  have x1 i : x i<1 := by
    have b : x i≤∑ j,x j := single_le_sum (fun j _ => inv_nonneg.mpr (ap j).le) (mem_univ i)
    linarith only [b,hs,hs1,traceC]
  have a1 i : 1<a i := by
    have k : 1/(a i)<1 := by simpa only [one_div] using x1 i
    simpa using (div_lt_iff₀ (ap i)).mp k
  have he : C-1=(-1:ℝ) • (1 : Square d)+C := by rw [neg_one_smul]; abel
  have nge i : (-1:ℝ)+a i≠0 := by linarith only [a1 i]
  have traceD : (C-1)⁻¹.trace=∑ i,y i := by
    rw [he,ProjectorLimit.trace_resolvent hC.isHermitian (-1) nge]
    simp [y,a,sub_eq_add_neg,add_comm]
  have squareD : ((C-1)⁻¹*(C-1)⁻¹).trace=∑ i,(y i)^2 := by
    rw [he,squared_shift_trace C hC.isHermitian (-1) nge]
    simp [y,a,sub_eq_add_neg,add_comm]
  have dp : (C-1).PosDef := by
    let E := Unitary.conjStarAlgAut ℝ _ hC.isHermitian.eigenvectorUnitary
    have eig : C=E (diagonal a) := by simpa [E,a,Function.comp_def] using hC.isHermitian.spectral_theorem
    have e : C-1=E (diagonal (fun i => a i-1)) := by
      rw [show diagonal (fun i => a i-1)=diagonal a-(1:Square d) by
        ext i j; by_cases h : i=j <;> simp [h,Matrix.one_apply],map_sub,map_one,←eig]
    rw [e]
    have hu : IsUnit (hC.isHermitian.eigenvectorUnitary : Square d) :=
      Matrix.isUnit_of_left_inverse (Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary)
    exact (posDef_diagonal_iff.mpr (fun i => sub_pos.mpr (a1 i))).mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_of_isUnit hu)
  have xy i : y i-x i=1*(x i*y i) := by
    dsimp only [x,y]
    field_simp [(ap i).ne',(sub_pos.mpr (a1 i)).ne']
    <;> ring
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have b := VolumePaper.Design.reciprocal_gap x y zero_lt_one
    (fun i => inv_pos.mpr (ap i)) (fun i => inv_pos.mpr (sub_pos.mpr (a1 i))) xy
    (by rw [one_mul,←traceC]; exact hs.trans hs1.le)
  refine ⟨dp,?_,?_⟩
  · simpa only [traceD,traceC] using b.1
  · rw [squareD,traceC,traceD]
    exact (by linarith only [hs,traceC] : 1-s≤1/1-∑ i,x i).trans b.2

#print axioms head_lower_shift

end
end VolumePaper.ExpansionSpectralMean
