import VolumePaper.FixedEndFormulaChartEndpoints

namespace VolumePaper.FixedEnd
open Finset Set NamedIntegerTerm NamedRealFormula

def chartNearbyFormula {V : Type} {n : ℕ} (h : ℕ)
    (w z : Fin n→NamedIntegerTerm V) : NamedRealFormula V :=
  allFin n fun i =>
    (le (.mul (.c ((2:ℤ)^h)) (.add (w i) (.neg (z i)))) (.c 1)).both
    (le (.mul (.c ((2:ℤ)^h)) (.add (z i) (.neg (w i)))) (.c 1))

theorem chart_nearby_formula_holds {V : Type} {n : ℕ} (h : ℕ)
    (w z : Fin n→NamedIntegerTerm V) (v : V→ℝ) :
    (chartNearbyFormula h w z).holds v ↔
      ∀ i,|(w i).value v-(z i).value v|≤(2:ℝ)⁻¹^h := by
  simp only [chartNearbyFormula,holds_allFin,NamedRealFormula.holds,holds_le,NamedIntegerTerm.value,
    Int.cast_pow,Int.cast_ofNat,Int.cast_one]
  apply forall_congr'
  intro i
  have e : (2:ℝ)⁻¹^h=1/(2:ℝ)^h := by rw [inv_pow,one_div]
  rw [e,abs_le,←neg_div,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith only [a,b]

def rationalDifferenceFormula {V : Type} (num : ℤ) (den : ℕ)
    (a b : NamedIntegerTerm V) : NamedRealFormula V :=
  (le (.c num) (.mul (.c den) (.add a (.neg b)))).either
  (le (.c num) (.mul (.c den) (.add b (.neg a))))

theorem rational_difference_formula_holds {V : Type} (num : ℤ) (den : ℕ)
    (dp : 0<den) (a b : NamedIntegerTerm V) (v : V→ℝ) :
    (rationalDifferenceFormula num den a b).holds v ↔
      (num:ℝ)/den≤|a.value v-b.value v| := by
  simp only [rationalDifferenceFormula,holds_either,holds_le,NamedIntegerTerm.value,
    Int.cast_natCast]
  rw [le_abs,div_le_iff₀ (by exact_mod_cast dp : (0:ℝ)<den),
    div_le_iff₀ (by exact_mod_cast dp : (0:ℝ)<den)]
  constructor <;> rintro (h | h)
  · left; nlinarith only [h]
  · right; nlinarith only [h]
  · left; nlinarith only [h]
  · right; nlinarith only [h]

/-- The finite sentence testing for a violation of a given dyadic
modulus on the entire physical chart. -/
def chartCapFailureFormula {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (num : ℤ) (den h : ℕ) : NamedRealFormula V :=
  .vecEx n (.vecEx n (.vecEx 2
    (let W (i : Fin n) : NamedIntegerTerm (Fin 2⊕(Fin n⊕(Fin n⊕V))) :=
      ((bound i : NamedIntegerTerm (Fin n⊕V)).lift).lift
     let Z (i : Fin n) : NamedIntegerTerm (Fin 2⊕(Fin n⊕(Fin n⊕V))) :=
      (bound i : NamedIntegerTerm (Fin n⊕(Fin n⊕V))).lift
     let a := bound (0 : Fin 2)
     let b := bound (1 : Fin 2)
     (closedChartFormula H p W).both ((closedChartFormula H p Z).both
       ((chartNearbyFormula h W Z).both ((chartGraphFormula H W a).both
        ((chartGraphFormula H Z b).both (rationalDifferenceFormula num den a b))))))))

theorem chart_cap_failure_formula_holds {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (hp : p∉H) (hn : H.card<n) (num : ℤ) (den h : ℕ) (dp : 0<den) (v : V→ℝ) :
    (chartCapFailureFormula H p num den h).holds v ↔
      ∃ w∈closedChart H p,∃ z∈closedChart H p,
        (∀ i,|w i-z i|≤(2:ℝ)⁻¹^h) ∧ (num:ℝ)/den≤|chartRatio H w-chartRatio H z| := by
  let W (i : Fin n) : NamedIntegerTerm (Fin 2⊕(Fin n⊕(Fin n⊕V))) :=
    ((bound i : NamedIntegerTerm (Fin n⊕V)).lift).lift
  let Z (i : Fin n) : NamedIntegerTerm (Fin 2⊕(Fin n⊕(Fin n⊕V))) :=
    (bound i : NamedIntegerTerm (Fin n⊕(Fin n⊕V))).lift
  have graphs (w z : Fin n→ℝ) (t : Fin 2→ℝ) (wm : w∈closedChart H p) (zm : z∈closedChart H p) :
      let V' := Sum.elim t (Sum.elim z (Sum.elim w v))
      ((chartGraphFormula H W (bound (0 : Fin 2))).holds V' ↔ t 0=chartRatio H w) ∧
      ((chartGraphFormula H Z (bound (1 : Fin 2))).holds V' ↔ t 1=chartRatio H z) := by
    let V' := Sum.elim t (Sum.elim z (Sum.elim w v))
    exact ⟨chart_graph_formula_holds H p hp hn W (bound 0) V' wm,
      chart_graph_formula_holds H p hp hn Z (bound 1) V' zm⟩
  simp only [chartCapFailureFormula,NamedRealFormula.holds,closed_chart_formula_holds,
    chart_nearby_formula_holds,rational_difference_formula_holds _ _ dp,
    NamedIntegerTerm.lift,value_rename,bound,NamedIntegerTerm.value,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨w,z,t,wm,zm,near,wa,zb,diff⟩
    have wa' := (graphs w z t wm zm).1.mp wa
    have zb' := (graphs w z t wm zm).2.mp zb
    exact ⟨w,wm,z,zm,near,by simpa only [wa',zb'] using diff⟩
  · rintro ⟨w,wm,z,zm,near,diff⟩
    let t : Fin 2→ℝ := Fin.cases (chartRatio H w) (fun _ => chartRatio H z)
    refine ⟨w,z,t,wm,zm,near,(graphs w z t wm zm).1.mpr rfl,
      (graphs w z t wm zm).2.mpr rfl,?_⟩
    exact diff

def chartCapFailureSentence {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (num : ℤ) (den h : ℕ) : IntegerRealFormula 0 :=
  (chartCapFailureFormula (V:=Empty) H p num den h).compile Empty.elim

#print axioms chart_cap_failure_formula_holds
end VolumePaper.FixedEnd
