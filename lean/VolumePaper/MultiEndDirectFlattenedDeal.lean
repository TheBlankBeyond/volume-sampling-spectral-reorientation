import VolumePaper.PairEndDirectCyclic

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- The original ordered contrast block has d batches, with exactly N
distinct axes in each batch. The case d=0 uses no contrast axes. -/
theorem direct_equal_contrast_deal {N d : ℕ} (v : Fin (N*d)→ℝ) (dec : Antitone v)
    (non : ∀j,0≤v j) {A : ℝ} (az : 0≤A) (cap : ∀j,v j≤A) :
    let w := fun (j : Fin d) (i : Fin N) => v (finProdFinEquiv (i,j))
    (∑j,∑i,w j i)=∑i,v i ∧ ∃lo : ℝ,∀j,lo≤∑i,w j i ∧ (∑i,w j i)≤lo+A := by
  classical
  let w := fun (j : Fin d) (i : Fin N) => v (finProdFinEquiv (i,j))
  have mass := finProdFinEquiv.sum_comp v
  rw [Fintype.sum_prod_type,sum_comm] at mass
  refine ⟨mass,?_⟩
  by_cases dp : 0<d
  · let last : Fin d := ⟨d-1,by omega⟩
    let z (i : ℕ) := if h:i<N*d then v ⟨i,h⟩ else 0
    have pos i : 0≤z i := by dsimp [z];split <;> first | apply non | exact le_rfl
    have ant : Antitone z := by
      intro i j ij
      by_cases h : j<N*d
      · simp only [z,dif_pos h,dif_pos (lt_of_le_of_lt ij h)]
        exact dec ij
      · simpa [z,h] using pos i
    have init : z 0≤A := by dsimp only [z];split <;> first | apply cap | exact az
    have sum (j : Fin d) : (∑t∈range N,z (j.val+d*t))=∑i,w j i := by
      rw [←Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl;intro i _
      have bound : j.val+d*i.val<N*d := (finProdFinEquiv (i,j)).isLt
      rw [show z (j.val+d*i.val)=v ⟨_,bound⟩ from dif_pos bound]
      rfl
    refine ⟨∑i,w last i,fun j=>⟨?_,?_⟩⟩
    · apply sum_le_sum;intro i _
      apply dec
      change j.val+d*i.val≤last.val+d*i.val
      have le : j.val≤last.val := by dsimp [last];have := j.isLt;omega
      omega
    · have hh := cyclic_round_spread z ant pos N j last
      rw [sum,sum] at hh
      linarith
  · exact ⟨0,fun j=>False.elim (by have := j.isLt;omega)⟩

/-- True partition of the fine tail, retaining every individual atom,
including when the fine tail is empty. -/
theorem direct_fine_deal {p s : ℕ} (pp : 0<p) (v : Fin s→ℝ) (dec : Antitone v)
    (non : ∀j,0≤v j) {A : ℝ} (az : 0≤A) (cap : ∀j,v j≤A) :
    ∃(d : Fin p→ℕ) (f : (Σi,Fin (d i))≃Fin s),
      let m := fun i => ∑a,v (f ⟨i,a⟩)
      (∑i,m i)=∑j,v j ∧ (∀i j,m i≤m j+A) ∧
      ∀i,(∑j,v j)-(p:ℝ)*A≤p*m i ∧ p*m i≤(∑j,v j)+(p:ℝ)*A := by
  obtain ⟨d,f,mass,spread,low⟩ := VolumePaper.PairEnd.sharp_cyclic_layout pp A v non dec az cap
  let m (i : Fin p) := ∑a,v (f ⟨i,a⟩)
  refine ⟨d,f,mass,spread,?_⟩
  intro i
  have ref := sum_le_sum (s:=univ) (fun j _=>spread i j)
  change (∑_ : Fin p,m i)≤∑j,(m j+A) at ref
  have e : (∑i,m i)=∑j,v j := mass
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,e] at ref
  exact ⟨by linarith only [low i,az],ref⟩

end VolumePaper.MultiEnd


