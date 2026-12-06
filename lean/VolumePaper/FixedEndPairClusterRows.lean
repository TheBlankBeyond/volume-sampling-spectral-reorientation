import VolumePaper.FixedEndPairGroupGeometry
import VolumePaper.FixedEndPairGroupArcs

namespace VolumePaper.FixedEnd.PairLocal
open Finset Real
open scoped Real BigOperators Classical
noncomputable section

structure ClusterRows (n : ℕ) where
  label : Fin n→Fin 3
  anchor : Fin 3→Fin n
  anchor_label : ∀g,label (anchor g)=g
  t : Fin n→ℝ
  θ : Fin n→ℝ
  t_pos : ∀i,0<t i
  total : ∑i,t i=(n:ℝ)
  center_cos : ∑i,t i*cos (θ i)=0
  center_sin : ∑i,t i*sin (θ i)=0

namespace ClusterRows
variable {n : ℕ} (C : ClusterRows n)
abbrev Row (g : Fin 3) := {i : Fin n // C.label i=g}
instance row_nonempty (g : Fin 3) : Nonempty (C.Row g) := ⟨⟨C.anchor g,C.anchor_label g⟩⟩
def card (g : Fin 3) : ℕ := Fintype.card (C.Row g)
def mass (g : Fin 3) : ℝ := ∑i : C.Row g,C.t i
def p (g : Fin 3) : ℝ := (C.card g:ℝ)/(n:ℝ)
def α (g : Fin 3) : ℝ := C.mass g/(n:ℝ)
def q (g : Fin 3) (i : C.Row g) : ℝ := C.t i/C.mass g
def X (g : Fin 3) : ℝ := ∑i : C.Row g,C.q g i*cos (C.θ i)
def Y (g : Fin 3) : ℝ := ∑i : C.Row g,C.q g i*sin (C.θ i)
def uniform (g : Fin 3) (_ : C.Row g) : ℝ := 1/(C.card g:ℝ)

include C in
theorem n_pos : 0<n := Nat.zero_lt_of_lt (C.anchor 0).isLt
theorem card_pos (g : Fin 3) : 0<C.card g := Fintype.card_pos
theorem mass_pos (g : Fin 3) : 0<C.mass g := sum_pos (fun i _ => C.t_pos i) univ_nonempty
theorem q_pos (g : Fin 3) (i : C.Row g) : 0<C.q g i := div_pos (C.t_pos i) (C.mass_pos g)
theorem q_sum (g : Fin 3) : ∑i,C.q g i=1 := by
  simp only [q,←sum_div]
  exact div_self (C.mass_pos g).ne'
theorem uniform_sum (g : Fin 3) : ∑i,C.uniform g i=1 := by
  have c : (C.card g:ℝ)≠0 := (Nat.cast_pos.mpr (C.card_pos g)).ne'
  simp only [uniform,sum_const,card_univ,nsmul_eq_mul]
  change (C.card g:ℝ)*(1/(C.card g:ℝ))=1
  field_simp

theorem regroup (f : Fin n→ℝ) : (∑g,∑i : C.Row g,f i)=∑i,f i := by
  let E := Equiv.sigmaFiberEquiv C.label
  have eq := E.sum_comp f
  rw [Fintype.sum_sigma] at eq
  exact eq

theorem card_total : ∑g,C.card g=n := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv C.label)
  simpa only [Fintype.card_sigma,Fintype.card_fin,card] using h

theorem p_sum : ∑g,C.p g=1 := by
  have cc : ∑g,(C.card g:ℝ)=(n:ℝ) := by exact_mod_cast C.card_total
  simp only [p,←sum_div,cc,div_self (show (n:ℝ)≠0 from Nat.cast_ne_zero.mpr C.n_pos.ne')]
theorem α_sum : ∑g,C.α g=1 := by
  simp only [α,←sum_div,mass,C.regroup,C.total,div_self (show (n:ℝ)≠0 from Nat.cast_ne_zero.mpr C.n_pos.ne')]
theorem α_pos (g : Fin 3) : 0<C.α g := div_pos (C.mass_pos g) (Nat.cast_pos.mpr C.n_pos)
theorem p_pos (g : Fin 3) : 0<C.p g := div_pos (Nat.cast_pos.mpr (C.card_pos g)) (Nat.cast_pos.mpr C.n_pos)

theorem mean_regroup (f : Fin n→ℝ) :
    (∑g,C.α g*(∑i : C.Row g,C.q g i*f i))=(∑i,C.t i*f i)/(n:ℝ) := by
  simp_rw [mul_sum]
  have e (g) (i : C.Row g) : C.α g*(C.q g i*f i)=(C.t i*f i)/(n:ℝ) := by
    unfold α q
    field_simp [(C.mass_pos g).ne']
  simp_rw [e,←sum_div]
  rw [C.regroup (fun i => C.t i*f i)]
theorem mean_cos : ∑g,C.α g*C.X g=0 := by
  change (∑g,C.α g*(∑i : C.Row g,C.q g i*cos (C.θ i)))=0
  rw [C.mean_regroup (fun i => cos (C.θ i)),C.center_cos,zero_div]
theorem mean_sin : ∑g,C.α g*C.Y g=0 := by
  change (∑g,C.α g*(∑i : C.Row g,C.q g i*sin (C.θ i)))=0
  rw [C.mean_regroup (fun i => sin (C.θ i)),C.center_sin,zero_div]

theorem count_mass_ratio (g : Fin 3) : C.p g/C.α g=(C.card g:ℝ)/C.mass g := by
  unfold p α
  field_simp [(C.mass_pos g).ne',Nat.cast_ne_zero.mpr C.n_pos.ne']

theorem group_mass_band {u v : ℝ} (lower : ∀i,u≤C.t i) (upper : ∀i,C.t i≤v) (g : Fin 3) :
    u*(C.card g:ℝ)≤C.mass g ∧ C.mass g≤v*(C.card g:ℝ) := by
  have l := sum_le_sum (s:=(univ:Finset (C.Row g))) (fun i _ => lower i)
  have h := sum_le_sum (s:=(univ:Finset (C.Row g))) (fun i _ => upper i)
  simpa [mass,card,mul_comm] using And.intro l h

theorem p_α_band {u v : ℝ} (lower : ∀i,u≤C.t i) (upper : ∀i,C.t i≤v) (g : Fin 3) :
    u*C.p g≤C.α g ∧ C.α g≤v*C.p g := by
  have h := C.group_mass_band lower upper g
  have d : 0≤(n:ℝ) := Nat.cast_nonneg n
  unfold p α
  rw [←mul_div_assoc,←mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right h.1 d,div_le_div_of_nonneg_right h.2 d⟩

theorem group_weight_band {u v : ℝ} (up : 0<u) (lower : ∀i,u≤C.t i) (upper : ∀i,C.t i≤v)
    (g : Fin 3) (i : C.Row g) : (u/v)/(C.card g:ℝ)≤C.q g i ∧ C.q g i≤(v/u)/(C.card g:ℝ) := by
  have h := C.group_mass_band lower upper g
  have c : (0:ℝ)<C.card g := Nat.cast_pos.mpr (C.card_pos g)
  have vp : 0<v := (C.t_pos i).trans_le (upper i)
  unfold q
  rw [div_div,div_div]
  exact ⟨div_le_div₀ (C.t_pos i).le (lower i) (C.mass_pos g) h.2,div_le_div₀ vp.le (upper i) (mul_pos up c) h.1⟩

theorem cross_wedges {σ : ℝ} (s0 : 0≤σ)
    (forward : ∀g : Fin 3,∀i : C.Row g,∀j : C.Row (g+1),σ≤sin (C.θ j-C.θ i)) :
    ∀g h : Fin 3,g≠h → σ≤|C.X g*C.Y h-C.Y g*C.X h| ∧ |C.X g*C.Y h-C.Y g*C.X h|≤1 := by
  have fwd (g : Fin 3) :=
    mean_sine_band (C.q g) (fun i => C.θ i) (C.q (g+1)) (fun i => C.θ i)
      (C.q_sum g) (C.q_sum (g+1)) (fun i => (C.q_pos _ i).le) (fun i => (C.q_pos _ i).le) σ (forward g)
  intro g h ne
  have cases : h=g+1 ∨ g=h+1 := by fin_cases g <;> fin_cases h <;> first | decide | exact False.elim (ne rfl)
  rcases cases with rfl|rfl
  · have H := fwd g
    change σ≤C.X g*C.Y (g+1)-C.Y g*C.X (g+1) ∧ _ at H
    rw [abs_of_nonneg (s0.trans H.1)]
    exact H
  · have H := fwd h
    change σ≤C.X h*C.Y (h+1)-C.Y h*C.X (h+1) ∧ _ at H
    rw [show C.X (h+1)*C.Y h-C.Y (h+1)*C.X h=-(C.X h*C.Y (h+1)-C.Y h*C.X (h+1)) by ring,
      abs_neg,abs_of_nonneg (s0.trans H.1)]
    exact H

theorem α_sine_bounds {σ : ℝ} (sp : 0<σ)
    (forward : ∀g : Fin 3,∀i : C.Row g,∀j : C.Row (g+1),σ≤sin (C.θ j-C.θ i)) (g : Fin 3) :
    σ/(2+σ)≤C.α g ∧ C.α g≤1/(1+2*σ) :=
  group_mass_from_wedges C.α C.X C.Y σ sp (fun j => (C.α_pos j).le) C.α_sum C.mean_cos C.mean_sin
    (C.cross_wedges sp.le forward) g

end ClusterRows
end
end VolumePaper.FixedEnd.PairLocal

