import VolumePaper.UniversalESP
import VolumePaper.Comparisons

namespace VolumePaper.Model
open Finset VolumeGeneral VolumePaper.Diffuse
open scoped BigOperators

/-- A mean-preserving two-coordinate transfer acts monotonically on the
physical adjacent elementary-symmetric quotient. -/
theorem universal_pair_ratio {n : ℕ} (v w : Fin n → ℝ) (i j : Fin n) (hij : i≠j)
    (ht : ∀ p, 0≤v p) (hout : ∀ p, p≠i → p≠j → v p=w p)
    (hs : v i + v j = w i + w j) (hp : v i * v j ≤ w i * w j) (k : ℕ)
    (hv : 0<elementary v k) (hw : 0<elementary w k) :
    elementary v (k+1)/elementary v k ≤ elementary w (k+1)/elementary w k := by
  classical
  let R := ((univ : Finset (Fin n)).erase i).erase j
  let l := i :: j :: R.toList
  have hR (p : Fin n) : p∈R ↔ p≠j ∧ p≠i := by simp [R]
  have hn : l.Nodup := by simp [l,R,hij,hij.symm,Finset.nodup_toList]
  have hall : l.toFinset = univ := by
    ext p
    by_cases pi : p=i <;> by_cases pj : p=j <;> simp_all [l,R]
  have eq (f : Fin n → ℝ) (d : ℕ) : esp (f i::f j::R.toList.map f) d=elementary f d := by
    simpa only [l,List.map_cons,hall,espOn,elementary] using universal_list_esp_labels f l hn d
  have hr : R.toList.map v=R.toList.map w := by
    apply List.map_congr_left
    intro p hp
    have h := (hR p).mp (Finset.mem_toList.mp hp)
    exact hout p h.2 h.1
  have hnon : ∀ x∈R.toList.map v,0≤x := by
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact ht q
  have H := VolumePaper.esp_pair_transfer (R.toList.map v) hnon ((k:ℤ)+1)
    (v i) (v j) (w i) (w j) (add_nonneg (ht i) (ht j)) hs hp
  rw [add_sub_cancel_right,←Nat.cast_succ,eq v (k+1),eq v k,hr,eq w k,eq w (k+1)] at H
  exact (div_le_div_iff₀ hv hw).mpr H

private def changePair {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) (c d : ℝ) (p : Fin n) : ℝ :=
  if p=i then c else if p=j then d else v p

private theorem pair_sum {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) (hij : i≠j)
    (c d : ℝ) (hs : c+d=v i+v j) : (∑ p, changePair v i j c d p) = ∑ p, v p := by
  classical
  let R := ((univ : Finset (Fin n)).erase i).erase j
  have eq (f : Fin n → ℝ) : ∑ p, f p = ((∑ p ∈ R, f p)+f j)+f i := by
    dsimp only [R]
    rw [Finset.sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      Finset.sum_erase_add _ _ (mem_univ i)]
  have tail : (∑ p ∈ R, changePair v i j c d p) = ∑ p ∈ R, v p := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpj,hpi⟩ : p≠j ∧ p≠i := by simpa [R] using hp
    simp [changePair,hpi,hpj]
  rw [eq (changePair v i j c d),eq v,tail]
  simp [changePair,hij.symm]
  linarith

private theorem signs {n : ℕ} (v : Fin n → ℝ) (a : ℝ) (hs : (∑ i, v i) = n*a)
    (h : ¬∀ i, v i=a) : (∃ i,v i<a) ∧ (∃ j,a<v j) := by
  by_contra! bad
  push Not at h
  obtain ⟨i,hi⟩ := h
  have eq : (∑ p, v p)= ∑ _ : Fin n,a := by simpa using hs
  by_cases low : ∃ i,v i<a
  · have hub := bad low
    obtain ⟨j,hj⟩ := low
    have hh := sum_lt_sum (s:=univ) (f:=v) (g:=fun _ => a) (fun j _ => hub j)
      ⟨j,mem_univ _,hj⟩
    linarith
  · push Not at low
    have hh := sum_lt_sum (s:=univ) (f:=fun _ => a) (g:=v) (fun j _ => low j)
      ⟨i,mem_univ _,lt_of_le_of_ne (low i) hi.symm⟩
    linarith


private theorem append_positive {r t : ℕ} (h : Fin r → ℝ) (g : Fin t → ℝ)
    (hh : ∀ i,0<h i) (hg : ∀ i,0<g i) : ∀ i, 0<Fin.append h g i := by
  apply Fin.addCases <;> simpa

/-- Replacing a positive suffix by its average increases the adjacent ESP
quotient, with its positive prefix fixed. -/
theorem universal_average_suffix {r t k : ℕ} (hk : k ≤ r+t) (h : Fin r → ℝ)
    (hh : ∀ i,0<h i) (a : ℝ) (ha : 0<a) (g : Fin t → ℝ) (hg : ∀ i,0<g i)
    (hs : (∑ i,g i)=t*a) :
    elementary (Fin.append h g) (k+1)/elementary (Fin.append h g) k ≤
    elementary (Fin.append h (fun _ : Fin t => a)) (k+1)/elementary (Fin.append h (fun _ : Fin t => a)) k := by
  classical
  let bad (b : Fin t → ℝ) := univ.filter fun i => b i ≠ a
  generalize hcount : (bad g).card = c
  induction c using Nat.strong_induction_on generalizing g with
  | h c ih =>
    by_cases hall : ∀ i,g i=a
    · have e : g=fun _ => a := funext hall
      rw [e]
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := signs g a hs hall
    have hij : i≠j := by rintro rfl; linarith
    let b := changePair g i j a (g i+g j-a)
    have hbi : b i=a := by simp [b,changePair]
    have hbj : b j=g i+g j-a := by simp [b,changePair,hij.symm]
    have hout (p) (pi : p≠i) (pj : p≠j) : b p=g p := by simp [b,changePair,pi,pj]
    have hbpos (p) : 0<b p := by
      by_cases pi : p=i
      · simpa [pi,hbi] using ha
      by_cases pj : p=j
      · rw [pj,hbj]; linarith [hg i]
      rw [hout p pi pj]; exact hg p
    have hbcount : bad b ⊂ bad g := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro p hp
        simp only [bad,mem_filter,mem_univ,true_and] at hp ⊢
        by_cases pi : p=i
        · simpa [pi] using hi.ne
        by_cases pj : p=j
        · simpa [pj] using hj.ne'
        rwa [hout p pi pj] at hp
      · intro eq
        have hmg : i ∈ bad g := by simp [bad,hi.ne]
        rw [←eq] at hmg
        simp [bad,hbi] at hmg
    have hbs : (∑ p, b p)=t*a := (pair_sum g i j hij _ _ (by ring)).trans hs
    apply LE.le.trans _ (ih (bad b).card (hcount ▸ Finset.card_lt_card hbcount) b hbpos hbs rfl)
    have h1 := append_positive h g hh hg
    have h2 := append_positive h b hh hbpos
    apply universal_pair_ratio _ _ (i.natAdd r) (j.natAdd r) (by simpa using hij)
      (fun q => (h1 q).le) _ _ _ k (universal_elementary_positive hk _ h1)
      (universal_elementary_positive hk _ h2)
    · apply Fin.addCases
      · simp
      · intro p pi pj
        simp only [Fin.append_right]
        exact (hout p (fun eq => pi (eq ▸ rfl)) (fun eq => pj (eq ▸ rfl))).symm
    · simp [hbi,hbj]
    · simp [hbi,hbj]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hj.le)]

theorem universal_pack_den_pos {r t : ℕ} (f : Fin r → ℝ) (hf : ∀ i,0≤f i) :
    0<elementary (Fin.append f (fun _ : Fin t => 1)) t := by
  classical
  let w := Fin.append f (fun _ : Fin t => (1:ℝ))
  have hw : ∀ i,0≤w i := by apply Fin.addCases <;> simp [w,hf]
  let e : Fin t ↪ Fin (r+t) := ⟨Fin.natAdd r,by intro a b h; simpa using h⟩
  let J := univ.map e
  apply sum_pos' (fun I _ => prod_nonneg (fun i _ => hw i))
  refine ⟨J,mem_powersetCard.mpr ⟨subset_univ _,by simp [J]⟩,?_⟩
  apply prod_pos
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  simp [e,w]

/-- Concentrating a capped prefix of fixed mass to zeroes, ones, and at most
one fractional coordinate decreases the inverse-coordinate ESP quotient. -/
theorem universal_concentrate_head {r t : ℕ} (hr : 1≤r) (f : Fin r → ℝ)
    (hf : ∀ i,0≤f i ∧ f i≤1) :
    ∃ b : Fin r → ℝ, (∀ i,0≤b i ∧ b i≤1) ∧ (∑ i,b i)=(∑ i,f i) ∧
      (∃ p : Fin r, ∀ i,i≠p → b i=0 ∨ b i=1) ∧
      elementary (Fin.append b (fun _ : Fin t => 1)) (t+1) / elementary (Fin.append b (fun _ : Fin t => 1)) t ≤
      elementary (Fin.append f (fun _ : Fin t => 1)) (t+1) / elementary (Fin.append f (fun _ : Fin t => 1)) t := by
  classical
  let E (b : Fin r → ℝ) := Fin.append b (fun _ : Fin t => (1:ℝ))
  let bad (b : Fin r → ℝ) := univ.filter fun p => b p≠0 ∧ b p≠1
  generalize hcount : (bad f).card=N
  induction N using Nat.strong_induction_on generalizing f with
  | h N ih =>
    by_cases hp : ∃ p : Fin r, ∀ i,i≠p → f i=0 ∨ f i=1
    · exact ⟨f,hf,rfl,hp,le_rfl⟩
    have hbad : ∃ p,f p≠0 ∧ f p≠1 := by
      by_contra! h
      apply hp
      exact ⟨⟨0,by omega⟩,fun p _ => or_iff_not_imp_left.mpr (h p)⟩
    obtain ⟨i,hi0,hi1⟩ := hbad
    push Not at hp
    obtain ⟨j,hji,hj0,hj1⟩ := hp i
    let c := min 1 (f i+f j)
    let d := f i+f j-c
    let b := changePair f i j c d
    have bi : b i=c := by simp [b,changePair]
    have bj : b j=d := by simp [b,changePair,hji]
    have bo (p) (pi : p≠i) (pj : p≠j) : b p=f p := by simp [b,changePair,pi,pj]
    have hc : 0≤c ∧ c≤1 := ⟨le_min zero_le_one (add_nonneg (hf i).1 (hf j).1),min_le_left ..⟩
    have hd : 0≤d ∧ d≤1 := by
      dsimp [c,d]
      by_cases he : 1≤f i+f j
      · rw [min_eq_left he]; constructor <;> linarith [(hf i).2,(hf j).2]
      · rw [min_eq_right (le_of_not_ge he)]; simp
    have hb (p) : 0≤b p ∧ b p≤1 := by
      by_cases pi : p=i
      · simpa [pi,bi] using hc
      by_cases pj : p=j
      · simpa [pj,bj] using hd
      rw [bo p pi pj]; exact hf p
    have hcount' : bad b ⊂ bad f := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro p h
        simp only [bad,mem_filter,mem_univ,true_and] at h ⊢
        by_cases pi : p=i
        · simpa [pi] using And.intro hi0 hi1
        by_cases pj : p=j
        · simpa [pj] using And.intro hj0 hj1
        rwa [bo p pi pj] at h
      · intro eq
        have hmi : i∈bad b := eq ▸ (by simp [bad,hi0,hi1])
        have hmj : j∈bad b := eq ▸ (by simp [bad,hj0,hj1])
        by_cases he : 1≤f i+f j
        · simp [bad,bi,c,min_eq_left he] at hmi
        · simp [bad,bj,d,c,min_eq_right (le_of_not_ge he)] at hmj
    have hs : c+d=f i+f j := by dsimp [d]; ring
    have hprod : c*d≤f i*f j := by
      by_cases he : 1≤f i+f j
      · dsimp [d,c]; rw [min_eq_left he]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hf i).2) (sub_nonneg.mpr (hf j).2)]
      · dsimp [d,c]; rw [min_eq_right (le_of_not_ge he)]
        simpa using mul_nonneg (hf i).1 (hf j).1
    obtain ⟨w,hw,hws,hwp,hwr⟩ := ih (bad b).card (hcount ▸ Finset.card_lt_card hcount') b hb rfl
    refine ⟨w,hw,hws.trans (pair_sum f i j hji.symm c d hs),hwp,hwr.trans ?_⟩
    have hnon : ∀ p,0≤E b p := by apply Fin.addCases <;> simp [E,fun p => (hb p).1]
    apply universal_pair_ratio (E b) (E f) (i.castAdd t) (j.castAdd t) (by simpa using hji.symm)
      hnon _ _ _ t (universal_pack_den_pos b (fun p => (hb p).1)) (universal_pack_den_pos f (fun p => (hf p).1))
    · apply Fin.addCases
      · intro p pi pj
        exact (by simpa [E] using bo p (fun eq => pi (eq ▸ rfl)) (fun eq => pj (eq ▸ rfl)))
      · simp [E]
    · simpa [E,bi,bj] using hs
    · simpa [E,bi,bj] using hprod

#print axioms universal_average_suffix
#print axioms universal_concentrate_head
end VolumePaper.Model
