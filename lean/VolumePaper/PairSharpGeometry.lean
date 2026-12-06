import VolumePaper.PairSharpClassification

namespace VolumePaper.PairSharp
open VolumePaper.Model Finset
noncomputable section
set_option maxHeartbeats 1600000

def lineSlope (c : Fin 3) : ℝ := if c=0 then 0 else if c=1 then Real.sqrt 3 else -Real.sqrt 3
def lineWidth (c : Fin 3) : ℝ := if c=0 then 2 else 1

private theorem slope_inj : Function.Injective lineSlope := by
  intro c d h
  have hp : 0 < Real.sqrt 3 := by positivity
  fin_cases c <;> fin_cases d <;> first | rfl | (norm_num [lineSlope] at h <;> exfalso <;> linarith)

/-- A single scaled planar rotation and individual row signs take every
maximizer to the three explicit directions (2,0), (1,√3), (1,-√3).
The fibers specify the row permutation, with all three class sizes n/3. -/
theorem classified_rows {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0<t)
    (U : RMat n 2) (hU : Parseval U) (h : ∀ i j, i≠j → F n t ≤ rowCost U i j t) :
    ∃ A B : ℝ, ∃ c : Fin n → Fin 3, ∃ s : Fin n → ℝ,
      A^2+B^2=2*n ∧ (∀ g, 3*(univ.filter (fun i => c i=g)).card=n) ∧
      ∀ i, s i ^ 2=1 ∧ A*U i 0+B*U i 1=s i*lineWidth (c i) ∧
        A*U i 1-B*U i 0=s i*lineWidth (c i)*lineSlope (c i) := by
  classical
  obtain ⟨norms,areas,counts,_⟩ := optimal_invariants hn ht U hU h
  let N : ℝ := n
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  let o : Fin n := ⟨0,by omega⟩
  let A := N*U o 0
  let B := N*U o 1
  let X := fun i => A*U i 0+B*U i 1
  let Y := fun i => A*U i 1-B*U i 0
  have nm (i) : U i 0 ^ 2 + U i 1 ^ 2 = 2/N := norms i
  have AB : A^2+B^2 = 2*N := by
    calc
      _ = N^2*(U o 0 ^ 2 + U o 1 ^ 2) := by dsimp [A,B]; ring
      _ = _ := by rw [nm]; field_simp
  have circle (i) : X i^2+Y i^2=4 := by
    calc
      _ = (A^2+B^2)*(U i 0^2+U i 1^2) := by dsimp [X,Y]; ring
      _ = _ := by rw [AB,nm]; field_simp; norm_num
  have ys (i) : Y i^2=0 ∨ Y i^2=3 := by
    have eq : Y i^2 = N^2 * VolumePlanar.minor (U · 0) (U · 1) o i := by
      dsimp [Y,A,B,VolumePlanar.minor]; ring
    rcases areas o i with hz | hz
    · left; rw [eq,hz,mul_zero]
    · right; rw [eq,hz]; change N^2*(3/N^2)=3; field_simp
  have h3 : Real.sqrt 3 ^ 2=3 := Real.sq_sqrt (by norm_num)
  have dirs (i) : ∃ c : Fin 3, X i^2=(lineWidth c)^2 ∧ Y i=X i*lineSlope c := by
    rcases ys i with hz | hz
    · exact ⟨0,by norm_num [lineWidth]; linarith [circle i],
        by norm_num [lineSlope]; nlinarith⟩
    have hx : X i ^ 2=1 := by linarith [circle i]
    have eq : Y i ^ 2 = (X i*Real.sqrt 3)^2 := by rw [mul_pow,hx,h3,one_mul,hz]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with hp | hp
    · exact ⟨1,by simpa [lineWidth] using hx,by simpa [lineSlope] using hp⟩
    · exact ⟨2,by simpa [lineWidth] using hx,by simpa [lineSlope] using hp⟩
  choose c hc hy using dirs
  have wid (g : Fin 3) : lineWidth g ≠ 0 := by unfold lineWidth; split <;> norm_num
  have xnz (i) : X i ≠ 0 := by
    intro hz
    have h' := hc i
    rw [hz,zero_pow (by decide : 2≠0)] at h'
    exact (pow_ne_zero 2 (wid _)) h'.symm
  have same (i j) : VolumePlanar.minor (U · 0) (U · 1) i j = 0 ↔ c j = c i := by
    have det : X i*Y j-Y i*X j = (A^2+B^2)*(U i 0*U j 1-U i 1*U j 0) := by
      dsimp [X,Y]; ring
    have slope : X i*Y j-Y i*X j = X i*X j*(lineSlope (c j)-lineSlope (c i)) := by
      rw [hy,hy]; ring
    have non : A^2+B^2 ≠ 0 := by rw [AB]; positivity
    unfold VolumePlanar.minor
    rw [sq_eq_zero_iff, ← mul_eq_zero_iff_left non, ← det, slope,
      mul_eq_zero_iff_left (mul_ne_zero (xnz i) (xnz j)),sub_eq_zero,slope_inj.eq_iff]
  let k (g : Fin 3) := (univ.filter (fun i => c i=g)).card
  have occ (g) : 3*k g ≤ n := by
    by_cases hex : ∃ i, c i=g
    · obtain ⟨i,rfl⟩ := hex
      have z := counts i
      simp_rw [same] at z
      exact z.le
    · push Not at hex
      simp [k,hex]
  have ks : k 0+k 1+k 2=n := by
    have z := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) univ c
    simpa [Fin.sum_univ_three,k] using z
  have keq (g : Fin 3) : 3*k g=n := by
    have h0 := occ 0; have h1 := occ 1; have h2 := occ 2
    fin_cases g
    · change 3*k 0=n; omega
    · change 3*k 1=n; omega
    · change 3*k 2=n; omega
  refine ⟨A,B,c,fun i => X i/lineWidth (c i),AB,keq,?_⟩
  intro i
  refine ⟨?_,?_,?_⟩
  · rw [div_pow,hc, div_self (pow_ne_zero 2 (wid _))]
  · change X i = _; rw [div_mul_cancel₀ _ (wid _)]
  · change Y i = _; rw [hy,div_mul_cancel₀ _ (wid _)]

end
end VolumePaper.PairSharp
