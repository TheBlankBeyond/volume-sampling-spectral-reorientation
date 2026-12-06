import VolumePaper.PairEndDirectRelative

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse
open scoped BigOperators
noncomputable section

/-- The exact second and third moments of the physical tail, with its
two largest atoms retained explicitly. The tail has unit mass. -/
theorem physical_tail_moment_enclosure {n : ℕ} (v : Fin n→ℝ) (v0 : ∀ i,0≤v i)
    (s : Finset (Fin n)) (i j : Fin n) (hi : i∈s) (hj : j∈s.erase i)
    (mass : (∑ q∈s,v q)=1) (ord : v j≤v i)
    (rest : ∀ q∈(s.erase i).erase j,v q≤v j) :
    let A := v i
    let B := v j
    let R := 1-A-B
    let u := espOn v s 2
    let t := espOn v s 3
    0≤R ∧ 0≤u ∧ u≤1 ∧ 0≤t ∧ (1-A)/2≤u ∧ (1-A^2-B^2-B*R)/2≤u ∧
      u≤(1-A^2-B^2)/2 ∧ t≤A*B*R+(A+B)*R^2/2+R^3/6 := by
  let A := v i
  let B := v j
  let R := 1-A-B
  let s₁ := s.erase i
  let q := s₁.erase j
  let u := espOn v s 2
  let t := espOn v s 3
  let u' := espOn v q 2
  let t' := espOn v q 3
  have pos (p : Finset (Fin n)) (k : ℕ) : 0≤espOn v p k :=
    sum_nonneg (fun a _ => prod_nonneg (fun b _ => v0 b))
  have z (p : Finset (Fin n)) : espOn v p 0=1 := by simp [espOn]
  have one (p : Finset (Fin n)) : espOn v p 1=∑ q∈p,v q := by simp [espOn,powersetCard_one]
  have bi (k : ℕ) : espOn v s (k+1)=espOn v s₁ (k+1)+A*espOn v s₁ k := by
    simpa only [insert_erase hi] using esp_insert v (notMem_erase i s) k
  have bj (k : ℕ) : espOn v s₁ (k+1)=espOn v q (k+1)+B*espOn v q k := by
    have hj' : j∈s₁ := hj
    simpa only [insert_erase hj'] using esp_insert v (notMem_erase j s₁) k
  have m : ∑ a∈q,v a=R := by
    have L := bi 0
    rw [bj 0,z,z,one,one,mass] at L
    dsimp [R]
    linarith only [L]
  have rp : 0≤R := m ▸ sum_nonneg (fun a _ => v0 a)
  have p2 := esp_two_moment v s
  rw [mass] at p2
  have sqPart : (∑ a∈s,v a^2)=A^2+B^2+∑ a∈q,v a^2 := by
    rw [←insert_erase hi, sum_insert (notMem_erase i s)]
    have h : (∑ a∈s₁,v a^2)=v j^2+∑ a∈q,v a^2 := by
      have hj' : j∈s₁ := hj
      simpa only [insert_erase hj'] using
        (sum_insert (f:=fun a => v a^2) (notMem_erase j s₁))
    change v i^2+(∑ a∈s₁,v a^2)=_
    rw [h]
    dsimp [A,B]; ring
  have each (a : Fin n) (ha : a∈s) : v a≤A := by
    by_cases ai : a=i
    · simp [ai,A]
    · by_cases aj : a=j
      · simpa [aj,A] using ord
      · exact (rest a (mem_erase.mpr ⟨aj,mem_erase.mpr ⟨ai,ha⟩⟩)).trans ord
  have sqTot : (∑ a∈s,v a^2)≤A := by
    calc
      _ ≤ ∑ a∈s,A*v a := sum_le_sum fun a ha => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (each a ha) (v0 a)
      _ = _ := by rw [←mul_sum,mass,mul_one]
  have sqUpper : (∑ a∈q,v a^2)≤B*R := by
    calc
      _ ≤ ∑ a∈q,B*v a := sum_le_sum fun a ha => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (rest a ha) (v0 a)
      _ = _ := by rw [←mul_sum,m]
  have sq0 : 0≤∑ a∈q,v a^2 := sum_nonneg (fun a _ => sq_nonneg _)
  have third : t=A*B*R+(A+B)*u'+t' := by
    dsimp only [t,u',t']
    rw [bi 2,bj 2,bj 1,one,m]
    ring
  have u'_bound : u'≤R^2/2 := by
    have c := esp_count v v0 q 1
    rw [one,m] at c
    norm_num at c
    dsimp [u']; nlinarith only [c]
  have t'_bound : t'≤R^3/6 := by
    have c := esp_count v v0 q 2
    norm_num at c
    change 3*t'≤(∑ a∈q,v a)*u' at c
    rw [m] at c
    exact (show t'≤R*u'/3 by linarith only [c]).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left u'_bound rp])
  change 0≤R ∧ 0≤u ∧ u≤1 ∧ 0≤t ∧ (1-A)/2≤u ∧ (1-A^2-B^2-B*R)/2≤u ∧
    u≤(1-A^2-B^2)/2 ∧ t≤A*B*R+(A+B)*R^2/2+R^3/6
  change 2*u=1^2-∑ a∈s,v a^2 at p2
  refine ⟨rp,pos s 2,?_,pos s 3,?_,?_,?_,?_⟩
  · linarith only [p2,sum_nonneg (s:=s) (fun a _ => sq_nonneg (v a))]
  · linarith only [p2,sqTot]
  · linarith only [p2,sqPart,sqUpper]
  · linarith only [p2,sqPart,sq0]
  · rw [third]
    have nn : 0≤A+B := add_nonneg (v0 i) (v0 j)
    nlinarith only [t'_bound,mul_le_mul_of_nonneg_left u'_bound nn]

#print axioms physical_tail_moment_enclosure
end
end VolumePaper.PairEnd
