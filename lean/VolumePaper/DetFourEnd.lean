import VolumePaper.DetFourLaw
import VolumePaper.DetFourTheorem
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Basic

namespace VolumePaper.DetFourEnd

open Finset Matrix VolumePaper.Model VolumePaper.DetFour
open scoped BigOperators
noncomputable section

private def draw (i : Fin 6) : ℝ :=
  if i = 0 then Real.sqrt 3 else if i = 1 then -Real.sqrt 3 else 0

private theorem draw_sq_shift (a b : ℝ) :
    ∑ i : Fin 6, (b+a*draw i)^2 = 6*(b^2+a^2) := by
  have hs : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp [Fin.sum_univ_succ, draw]
  linear_combination 2*a^2*hs

private theorem draw_four_shift (a b : ℝ) :
    ∑ i : Fin 6, (b+a*draw i)^4 = 6*(b^4+6*a^2*b^2+3*a^4) := by
  have hs : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp [Fin.sum_univ_succ, draw]
  linear_combination (12*a^2*b^2 + 2*a^4*(Real.sqrt 3 ^ 2+3))*hs

def dotDraw {d : ℕ} (a : Fin d → ℝ) (u : Fin d → Fin 6) : ℝ :=
  ∑ j, a j * draw (u j)

theorem linear_moments (d : ℕ) (a : Fin d → ℝ) :
    (∑ u : Fin d → Fin 6, dotDraw a u ^ 2) = (6 : ℝ)^d * ∑ j, a j^2 ∧
    (∑ u : Fin d → Fin 6, dotDraw a u ^ 4) = (6 : ℝ)^d * (3*(∑ j, a j^2)^2) := by
  induction d with
  | zero => simp [dotDraw]
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => Fin 6)
    let b : Fin d → ℝ := fun j => a j.succ
    have hs (s : Fin 6) (u : Fin d → Fin 6) :
        dotDraw a (e (s,u)) = dotDraw b u + a 0*draw s := by
      rw [dotDraw, Fin.sum_univ_succ]
      simp [e,b,dotDraw,add_comm]
    have reduce (k : ℕ) : (∑ u, dotDraw a u ^ k) =
        ∑ u : Fin d → Fin 6, ∑ s : Fin 6, (dotDraw b u+a 0*draw s)^k := by
      rw [← e.sum_comp (fun u => dotDraw a u ^ k), Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro u _
      exact sum_congr rfl fun s _ => congrArg (fun z : ℝ => z^k) (hs s u)
    obtain ⟨ih2,ih4⟩ := ih b
    constructor
    · rw [reduce, Fin.sum_univ_succ, pow_succ]
      simp only [draw_sq_shift, ← mul_sum, sum_add_distrib, ih2, sum_const, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, card_univ]
      change _ = _ * (a 0^2 + ∑ j, b j^2)
      ring
    · rw [reduce, Fin.sum_univ_succ, pow_succ]
      simp only [draw_four_shift, ← mul_sum, sum_add_distrib, ih2, ih4, sum_const,
        nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, card_univ]
      change _ = _ * (3*(a 0^2 + ∑ j, b j^2)^2)
      ring

private theorem sum_cons {Ω : Type*} [Fintype Ω] {q : ℕ}
    (f : (Fin (q+1) → Ω) → ℝ) :
    (∑ u, f u) = ∑ s : Ω, ∑ u : Fin q → Ω, f (Fin.cons s u) := by
  let e := Fin.consEquiv (fun _ : Fin (q+1) => Ω)
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_additive_moments {Ω : Type*} [Fintype Ω]
    (g : Ω → ℝ) (S : ℝ) (hg : ∑ u, g u = (Fintype.card Ω : ℝ)*S)
    (hg2 : ∑ u, g u ^ 2 = (Fintype.card Ω : ℝ)*(3*S^2)) (q : ℕ) :
    let M := (Fintype.card Ω : ℝ)
    ((∑ u : Fin q → Ω, ∑ j, g (u j)) = M^q*(q : ℝ)*S) ∧
    ((∑ u : Fin q → Ω, (∑ j, g (u j))^2) =
      M^q*(q : ℝ)*((q : ℝ)+2)*S^2) ∧
    ((∑ u : Fin q → Ω, ∑ j, g (u j)^2) = M^q*(q : ℝ)*(3*S^2)) := by
  dsimp only
  let M := (Fintype.card Ω : ℝ)
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨h1,h2,h4⟩ := ih
    have c : (Fintype.card (Fin q → Ω) : ℝ) = M^q := by simp [M]
    have p (s : Ω) (u : Fin q → Ω) : (g s + ∑ j, g (u j))^2 =
        (g s)^2 + (2*g s)*(∑ j, g (u j)) + (∑ j, g (u j))^2 := by ring
    refine ⟨?_,?_,?_⟩
    · rw [sum_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib,
        sum_const, card_univ, nsmul_eq_mul, c, h1, Nat.cast_succ]
      rw [← mul_sum, hg, pow_succ]
      change _ = M^q*M*((q : ℝ)+1)*S
      ring
    · rw [sum_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, p, sum_add_distrib,
        sum_const, card_univ, nsmul_eq_mul, c, ← mul_sum, h1, ← sum_mul, hg,
        Nat.cast_succ]
      rw [hg2, h2, pow_succ]
      change _ = M^q*M*((q : ℝ)+1)*((q : ℝ)+1+2)*S^2
      ring
    · rw [sum_cons]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib,
        sum_const, card_univ, nsmul_eq_mul, c, Nat.cast_succ]
      rw [← mul_sum, hg2, h4, pow_succ]
      change _ = M^q*M*((q : ℝ)+1)*(3*S^2)
      ring

/-- After fixing a common set of rows, its square-determinant extensions
are squares of independent linear forms. The aggregate identity is
the exact fourth-moment-to-product-moment conversion. -/
theorem extension_moments {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (a : Fin d → ℝ) :
    (∑ u : ι → Fin d → Fin 6, (∑ j, dotDraw a (u j)^2)^2) =
      (((Fintype.card ι : ℝ) + 2)/3) *
        ∑ u : ι → Fin d → Fin 6, ∑ j, dotDraw a (u j)^4 := by
  classical
  let q := Fintype.card ι
  let e := Fintype.equivFin ι
  let er := Equiv.arrowCongr e (Equiv.refl (Fin d → Fin 6))
  let S := ∑ j, a j^2
  have c : (Fintype.card (Fin d → Fin 6) : ℝ) = (6 : ℝ)^d := by simp
  obtain ⟨h1,h2⟩ := linear_moments d a
  have h2' : ∑ u : Fin d → Fin 6, (dotDraw a u ^ 2)^2 =
      (Fintype.card (Fin d → Fin 6) : ℝ)*(3*S^2) := by
    simpa only [c, S, ← pow_mul, show 2*2=4 by decide] using h2
  obtain ⟨_,hs,hfour⟩ := sum_additive_moments (fun u => dotDraw a u^2) S
    (by simpa only [c,S] using h1) h2' q
  rw [← er.symm.sum_comp (fun u : ι → Fin d → Fin 6 => (∑ j, dotDraw a (u j)^2)^2),
    ← er.symm.sum_comp (fun u : ι → Fin d → Fin 6 => ∑ j, dotDraw a (u j)^4)]
  have reindex (u : Fin q → Fin d → Fin 6) (k : ℕ) :
      (∑ j, dotDraw a (er.symm u j)^k) = ∑ j, dotDraw a (u j)^k :=
    by simpa [er, Equiv.arrowCongr] using e.sum_comp (fun j => dotDraw a (u j)^k)
  simp_rw [reindex]
  rw [hs, ← show (∑ u : Fin q → Fin d → Fin 6, ∑ j, (dotDraw a (u j)^2)^2) =
      ∑ u : Fin q → Fin d → Fin 6, ∑ j, dotDraw a (u j)^4 by simp [← pow_mul], hfour]
  change _ = ((q : ℝ)+2)/3 * _
  ring

private def appendRows {d : ℕ} (a : Fin (d+1) → ℝ)
    (M : RMat d (d+1)) : Square (d+1) :=
  of (Fin.cons a M)

private def rowCoefficients {d : ℕ} (M : RMat d (d+1)) (j : Fin (d+1)) : ℝ :=
  (-1)^(j : ℕ) * (M.submatrix id j.succAbove).det

private theorem appendRows_det {d : ℕ} (a : Fin (d+1) → ℝ) (M : RMat d (d+1)) :
    (appendRows a M).det = ∑ j, rowCoefficients M j * a j := by
  rw [det_succ_row_zero]
  apply sum_congr rfl
  intro j _
  have hm : (appendRows a M).submatrix Fin.succ j.succAbove = M.submatrix id j.succAbove :=
    by ext i k; rfl
  rw [hm]
  change (-1 : ℝ)^(j : ℕ) * a j * _ = _
  unfold rowCoefficients
  ring

private theorem extend_mass {n d : ℕ} (X : RMat n (d+1)) (H : Labels n)
    (eH : Fin d ≃ H) {i : Fin n} (hi : i ∉ H) :
    mass X (insert i H) = (appendRows (X i) (X.submatrix (Subtype.val ∘ eH) id)).det^2 := by
  classical
  let J := insert i H
  let f : Fin (d+1) → J := Fin.cons ⟨i, mem_insert_self _ _⟩ fun j =>
    ⟨(eH j).val, mem_insert_of_mem (eH j).property⟩
  have inj : Function.Injective f := by
    intro a b
    refine Fin.cases (motive := fun a => ∀ b, f a = f b → a = b) ?_ ?_ a b
    · exact Fin.cases (motive := fun b => f 0 = f b → 0 = b) (fun _ => rfl) (fun b he => by
      have h : i = (eH b).val := congrArg Subtype.val he
      exact (hi (h.symm ▸ (eH b).property)).elim)
    · intro a
      exact Fin.cases (motive := fun b => f a.succ = f b → a.succ = b) (fun he => by
        have h : (eH a).val = i := congrArg Subtype.val he
        exact (hi (h ▸ (eH a).property)).elim) (fun b he =>
        congrArg Fin.succ (eH.injective (Subtype.ext
          (show (eH a).val = (eH b).val from congrArg (fun j : J => j.val) he))))
  have cardJ : Fintype.card J = Fintype.card (Fin (d+1)) := by
    have hH : H.card = d := by simpa using (Fintype.card_congr eH).symm
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (card_insert_of_notMem hi).trans (by rw [hH])
  let e : Fin (d+1) ≃ J :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, cardJ.symm⟩)
  rw [show insert i H = J from rfl, mass_square X J e.symm,
    ← det_submatrix_equiv_self e]
  congr 2
  ext a b
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [rows,e,f,appendRows]
  · simp [rows,e,f,appendRows]

private theorem diagonal_count {n d : ℕ} (p : Labels n → ℝ) :
    (∑ H ∈ layer n d, ∑ i, flatten p i H ^ 2) = (d+1 : ℝ)*energy (d+1) p := by
  have e (H : Labels n) (hH : H ∈ layer n d) :
      (∑ i, flatten p i H ^ 2) =
        ∑ J ∈ layer n (d+1), if H ⊆ J then p J ^ 2 else 0 := by
    rw [← sum_flatten (fun J => p J^2) H (by rw [mem_layer.mp hH])]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ H <;> simp [flatten,hi]
  rw [sum_congr rfl e, sum_comm, energy, mul_sum]
  apply sum_congr rfl
  intro J hJ
  have hs : (layer n d).filter (· ⊆ J) = J.powersetCard d := by
    ext H
    simp [mem_powersetCard, and_comm]
  rw [← sum_filter, hs, sum_const, card_powersetCard, mem_layer.mp hJ, Nat.choose_succ_self_right]
  rw [nsmul_eq_mul]
  push_cast
  rfl

private abbrev Cube (n d : ℕ) := Fin n → Fin d → Fin 6

private def sample {n d : ℕ} (u : Cube n d) : RMat n d := of (fun i j => draw (u i j))

private theorem extension_average {n d k : ℕ} (hn : n=d+1+k) (H : Labels n)
    (hH : H.card=d) :
    (∑ u : Cube n (d+1), contract (mass (sample u)) (fun _ => 1) H ^ 2) =
      (1+(k : ℝ)/3)*(∑ u : Cube n (d+1), ∑ j, flatten (mass (sample u)) j H ^ 2) := by
  classical
  let Ω := Fin (d+1) → Fin 6
  let F := {i : Fin n // i ∈ H}
  let G := {i : Fin n // i ∉ H}
  let eH : Fin d ≃ F := (Fintype.equivOfCardEq (by simpa [F] using hH)).symm
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ H) (fun _ => Ω)
  have hc : Fintype.card G = k+1 := by
    have hcard : Fintype.card G = Hᶜ.card := by
      change Fintype.card {i : Fin n // i ∉ H} = _
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm))
    rw [hcard,card_compl,Fintype.card_fin,hH]
    omega
  let W (u : F → Ω) : RMat d (d+1) := of (fun i j => draw (u (eH i) j))
  let X (u : F → Ω) (v : G → Ω) := sample (e.symm (u,v))
  have flat (u : F → Ω) (v : G → Ω) (j : G) :
      flatten (mass (X u v)) j.val H =
        dotDraw (rowCoefficients (W u)) (v j)^2 := by
    rw [flatten, if_neg j.property, extend_mass _ H eH j.property]
    have row : X u v j = fun c => draw (v j c) := by
      funext c
      change draw ((e.symm (u,v)) j c) = _
      simp [e,j.property]
    have rest : (X u v).submatrix (Subtype.val ∘ eH) id = W u := by
      ext a b
      change draw ((e.symm (u,v)) (eH a).val b) = draw (u (eH a) b)
      simp [e,(eH a).property]
    rw [row,rest,appendRows_det]
    rfl
  have sum_flat (u : F → Ω) (v : G → Ω) (q : ℕ) (hq : q ≠ 0) :
      (∑ j, flatten (mass (X u v)) j H ^ q) =
        ∑ j : G, (dotDraw (rowCoefficients (W u)) (v j)^2)^q := by
    calc
      _ = ∑ j ∈ univ.filter (fun j : Fin n => j ∉ H), flatten (mass (X u v)) j H ^ q := by
        symm
        apply sum_subset (filter_subset _ _)
        intro j _ hj
        have hj' : j ∈ H := by simpa using hj
        simp [flatten,hj',zero_pow hq]
      _ = ∑ j : G, flatten (mass (X u v)) j.val H ^ q :=
        sum_subtype _ (by simp) _
      _ = _ := sum_congr rfl (fun j _ => congrArg (· ^ q) (flat u v j))
  have sum_out (u : F → Ω) (v : G → Ω) (q : ℕ) (hq : q ≠ 0) :
      (∑ j, flatten (mass (X u v)) j H ^ q) =
        ∑ j : G, dotDraw (rowCoefficients (W u)) (v j)^(2*q) := by
    rw [sum_flat u v q hq]
    simp_rw [pow_mul]
  rw [← e.symm.sum_comp (fun u => contract (mass (sample u)) (fun _ => 1) H ^ 2),
    ← e.symm.sum_comp (fun u => ∑ j, flatten (mass (sample u)) j H ^ 2),
    Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro u _
  change (∑ v : G → Ω, contract (mass (X u v)) (fun _ => 1) H ^ 2) =
    _ * ∑ v : G → Ω, ∑ j, flatten (mass (X u v)) j H ^ 2
  have h1 (v : G → Ω) := sum_out u v 1 (by decide)
  simp only [pow_one, Nat.mul_one] at h1
  simp only [contract,one_mul]
  simp_rw [h1, sum_out u _ 2 (by decide)]
  norm_num
  have E := extension_moments (ι := G) (rowCoefficients (W u))
  rw [hc] at E
  push_cast at E
  convert E using 1
  ring

private theorem average_identity {n d k : ℕ} (hn : n = d+1+k) :
    (∑ u : Cube n (d+1), rayNumerator (d+1) (mass (sample u)) (fun _ => 1)) =
    (1+(k:ℝ)/3)*((d:ℝ)+1)*(∑ u : Cube n (d+1), energy (d+1) (mass (sample u))) := by
  simp only [rayNumerator, Nat.add_sub_cancel, sum_comm (s := univ)]
  calc
    _ = ∑ H ∈ layer n d, (1+(k:ℝ)/3) *
        (∑ u : Cube n (d+1), ∑ j, flatten (mass (sample u)) j H ^ 2) :=
      sum_congr rfl (fun H hH => extension_average hn H (mem_layer.mp hH))
    _ = _ := by
      rw [← mul_sum, sum_comm, mul_assoc]
      simp_rw [diagonal_count, ← mul_sum]

private theorem sample_energy_pos {n m : ℕ} (hm : m ≤ n) :
    0 < ∑ u : Cube n m, energy m (mass (sample u)) := by
  let e := Fin.castLEEmb hm
  let J := univ.map e
  let u : Cube n m := fun i j => if i.val = j.val then 0 else 2
  have hJ : J ∈ layer n m := by simp [J]
  let eJ : Fin m ≃ J := (Equiv.ofInjective e e.injective).trans
    (Equiv.subtypeEquivRight (by simp [J]))
  have hX : (rows (sample u) J).submatrix eJ id =
      Matrix.diagonal (fun _ : Fin m => Real.sqrt 3) := by
    ext i j
    change draw (if i.val = j.val then 0 else 2) = _
    by_cases hij : i = j
    · subst j
      simp [draw]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hne, hij, Matrix.diagonal, draw]
  have hmJ : 0 < mass (sample u) J ^ 2 := by
    rw [mass_square _ _ eJ.symm, ← det_submatrix_equiv_self eJ, submatrix_submatrix]
    simp only [Function.id_comp, Equiv.symm_comp_self]
    change 0 < (((rows (sample u) J).submatrix eJ id).det ^ 2)^2
    rw [hX, det_diagonal]
    positivity
  apply hmJ.trans_le
  exact (single_le_sum (fun J _ => sq_nonneg (mass (sample u) J)) hJ).trans
    (single_le_sum (fun v _ => sum_nonneg (fun J _ => sq_nonneg (mass (sample v) J)))
      (mem_univ u))

/-- Worst fourth-power sampling mean over physical real Parseval frames. -/
def worstMean (n m : ℕ) : ℝ :=
  sSup {z | ∃ U : RMat n m, Parseval U ∧ z = samplingMean U}

/-- Finite moment matching proves the same lower bound as Gaussian tilting. -/
theorem mean_lower {m k : ℕ} (hm : 0 < m) :
    (m:ℝ)*(1+(k:ℝ)/3) ≤ worstMean (m+k) m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hbdd : BddAbove {z | ∃ U : RMat (d+1+k) (d+1), Parseval U ∧ z = samplingMean U} := by
    refine ⟨((d:ℝ)+1)/3*((k:ℝ)+1)*(1+2/(1:ℝ)), ?_⟩
    rintro _ ⟨U,hU,rfl⟩
    simpa only [Nat.cast_succ, Nat.cast_one, Nat.cast_zero, zero_add] using samplingMean_le rfl hm 1 le_rfl
      (show 1≤d+1 by omega) U hU
  have hz (U : RMat (d+1+k) (d+1)) (hU : Parseval U) :
      quotient (d+1) (mass U) (fun _ => 1) ≤ worstMean (d+1+k) (d+1)/(d+1:ℝ) := by
    have hd : (0:ℝ)<(d+1:ℕ) := by exact_mod_cast hm
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<(d:ℝ)+1)).mpr
    have hsup := le_csSup hbdd ⟨U,hU,rfl⟩
    rw [samplingMean_eq_density U hU hm] at hsup
    have ray := rayleigh_numerator (d+1) (mass U) (fun _ => 1)
    simp only [one_mul,mul_one] at ray
    rw [ray, mul_comm] at hsup
    simpa [quotient] using hsup
  have hsum := sum_le_sum (s := univ) (fun u (_ : u ∈ univ) =>
    raw_bound hm _ _ hz (sample u))
  rw [average_identity rfl] at hsum
  simp only [Nat.cast_succ, ← mul_assoc, ← mul_sum] at hsum
  have hsum' := (mul_le_mul_iff_left₀ (sample_energy_pos
    (show d+1 ≤ d+1+k by omega))).mp hsum
  have hD : (d:ℝ)+1 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hD] at hsum'
  simpa [mul_comm] using hsum'

/-- Uniform joint limit of the normalized worst sampling mean. -/
theorem mean_joint_limit :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      |worstMean (m+k) m / ((m:ℝ)*(k:ℝ)) - 1/3| < ε := by
  intro ε hε
  obtain ⟨s, hs⟩ := exists_nat_gt (2/ε)
  have hs0 : (0:ℝ) < (s:ℝ) := (div_pos (by norm_num) hε).trans hs
  have hs1 : 1 ≤ s := by exact_mod_cast (show 0<s by exact_mod_cast hs0)
  refine ⟨s*s, ?_⟩
  intro m hm k hk
  have hss : s ≤ s*s := Nat.le_mul_of_pos_right s (by omega)
  have hm' : 0 < m := by omega
  have hk' : 0 < k := by omega
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm'
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk'
  have hS : 1 ≤ (s:ℝ) := by exact_mod_cast hs1
  have hN : (s:ℝ)*(s:ℝ) ≤ k := by exact_mod_cast hk
  have den : 0 < (m:ℝ)*(k:ℝ) := mul_pos hM hK
  have hsup : worstMean (m+k) m ≤ (m:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)) := by
    unfold worstMean
    obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (show m≤m+k by omega)
    refine csSup_le ?_ ?_
    · exact ⟨samplingMean U,U,hU,rfl⟩
    rintro _ ⟨V,hV,rfl⟩
    exact samplingMean_le rfl hm' s hs1 (hss.trans hm) V hV
  have hlow : (1:ℝ)/3 ≤ worstMean (m+k) m / ((m:ℝ)*(k:ℝ)) := by
    apply (le_div_iff₀ den).mpr
    exact (by nlinarith only [hM] : (1:ℝ)/3*((m:ℝ)*(k:ℝ)) ≤ (m:ℝ)*(1+(k:ℝ)/3)).trans
      (mean_lower hm')
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  have haux : ((k:ℝ)+s)/(k:ℝ) ≤ 1+1/(s:ℝ) := by
    apply (div_le_iff₀ hK).mpr
    have hx : (s:ℝ) ≤ (k:ℝ)/(s:ℝ) := (le_div_iff₀ hs0).mpr hN
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith only [hx]
  have hh : ((m:ℝ)/3*((k:ℝ)+s)*(1+2/(s:ℝ)))/((m:ℝ)*(k:ℝ)) =
      (1/3)*(((k:ℝ)+s)/(k:ℝ))*(1+2/(s:ℝ)) := by
    field_simp [hM.ne']
    <;> ring
  have he : 2/(s:ℝ)<ε := (div_lt_iff₀ hs0).mpr (by
    have hx := (div_lt_iff₀ hε).mp hs
    nlinarith only [hx])
  have hz : (1:ℝ)/3*(1+1/(s:ℝ))*(1+2/(s:ℝ))≤1/3+2/(s:ℝ) := by
    have HH : 2/(s:ℝ)^2≤2/(s:ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hs0
      nlinarith only [mul_nonneg hs0.le (sub_nonneg.mpr hS)]
    field_simp [hs0.ne'] at HH ⊢
    nlinarith only [HH,hs0]
  have hb := div_le_div_of_nonneg_right hsup den.le
  rw [hh] at hb
  have hc := hb.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left haux (by norm_num)) (by positivity)).trans hz)
  linarith only [hc,he]

#print axioms mean_lower
#print axioms mean_joint_limit

end
end VolumePaper.DetFourEnd
