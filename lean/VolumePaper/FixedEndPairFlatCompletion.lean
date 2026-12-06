import VolumePaper.FixedEndPairFlatEven
import VolumePaper.FixedEndPairFlatSingleton

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model
open scoped BigOperators

private theorem extend_bound {n : ℕ} (hn : 1≤n) (u : Fin (n+1)→ℝ)
    (pos : ∀ j,0≤u j) (anti : Antitone u) (H : Square (n+1)) (ho : Orthogonal H)
    (flat : ∀ i,H i 0=1/Real.sqrt (n+1:ℕ))
    (diag : ∀ i,((n+1:ℕ):ℝ)*(∑ j : Fin n,u j.castSucc*(H i j.succ)^2)≤
      (1+2/((n+1:ℕ):ℝ))*(∑j : Fin n,u j.castSucc)) :
    ∃ Q : Square (n+2),Orthogonal Q ∧ (∀i,Q i 0=1/Real.sqrt (n+2:ℕ)) ∧
      ∀ i,((n+2:ℕ):ℝ)*(∑j,u j*(Q i j.succ)^2)≤(1+4/((n+1:ℕ):ℝ))*(∑j,u j) := by
  let N : ℝ := (n+1:ℕ)
  have N2 : 2≤N := by dsimp [N]; exact_mod_cast (by omega : 2≤n+1)
  have Np : 0<N := by linarith
  let L := ∑j : Fin n,u j.castSucc
  let z := u (Fin.last n)
  have z0 : 0≤z := pos _
  have L0 : 0≤L := sum_nonneg (fun j _ => pos _)
  have T0 : 0≤∑j,u j := sum_nonneg (fun j _ => pos _)
  have total : (∑j,u j)=L+z := Fin.sum_univ_castSucc u
  obtain ⟨Q,hQ,F,old,single⟩ := extend_flat_singleton H ho flat u
  have NX : ((n+2:ℕ):ℝ)=N+1 := by dsimp [N]; push_cast; ring
  have factor : (1+2/N)*((N+1)/N)≤1+4/N := by
    field_simp [Np]
    nlinarith only [N2,Np]
  have ratio : 0≤(N+1)/N := div_nonneg (by linarith) Np.le
  refine ⟨Q,hQ,F,fun i => Fin.cases ?_ (fun j => ?_) i⟩
  · rw [single]
    have lastLe (j : Fin (n+1)) : z≤u j := anti (Fin.le_last j)
    have Z := sum_le_sum (s:=univ) (fun i _ => lastLe i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at Z
    exact Z.trans (le_mul_of_one_le_left T0 (show 1≤1+4/N by linarith only [div_nonneg (by norm_num : (0:ℝ)≤4) Np.le]))
  · rw [old,NX]
    let E := ∑k : Fin n,u k.castSucc*(H j k.succ)^2
    have m : (N+1)*E≤(1+4/N)*L := calc
      _ = (N*E)*((N+1)/N) := by field_simp
      _ ≤ ((1+2/N)*L)*((N+1)/N) := mul_le_mul_of_nonneg_right (diag j) ratio
      _ = ((1+2/N)*((N+1)/N))*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right factor L0
    have zcap : z/N≤(1+4/N)*z := by
      have f : 1/N≤1+4/N := by field_simp [Np]; linarith
      simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using mul_le_mul_of_nonneg_right f z0
    change z/N+(N+1)*E≤(1+4/N)*(∑j,u j)
    rw [total,mul_add]
    linarith only [m,zcap]

/-- The original finite list of contrasts is retained in its sorted
order, with a flat physical signal column. The estimate is simultaneous
in every row and applies at both parities and every group size. -/
theorem flat_group_completion {q : ℕ} (u : Fin q→ℝ) (pos : ∀j,0≤u j) (anti : Antitone u) :
    ∃ Q : Square (q+1),Orthogonal Q ∧ (∀i,Q i 0=1/Real.sqrt (q+1:ℕ)) ∧
      ∀ i,((q+1:ℕ):ℝ)*(∑j,u j*(Q i j.succ)^2)≤(1+4/(q:ℝ))*(∑j,u j) := by
  rcases q with _|q
  · exact ⟨1,by simp [Orthogonal,Parseval],by intro i; fin_cases i; norm_num [Matrix.one_apply],by simp⟩
  let h := q/2
  have casesQ : q+1=h+1+h ∨ q+1=h+1+h+1 := by dsimp [h]; omega
  rcases casesQ with ev|od
  · revert u
    rw [ev]
    intro u pos anti
    obtain ⟨Q,ho,C,D⟩ := even_flat_completion h u pos anti
    refine ⟨Q,ho,C,fun i => (D i).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun j _ => pos _))
    push_cast
    have hp : 0<(h:ℝ)+1 := by positivity
    have qp : 0<(h:ℝ)+1+h := by positivity
    field_simp [hp,qp]
    linarith only [Nat.cast_nonneg (α:=ℝ) h]
  · revert u
    rw [od]
    intro u pos anti
    let v (j : Fin (h+1+h)) := u j.castSucc
    have p : ∀j,0≤v j := fun _ => pos _
    have a : Antitone v := fun i j ij => anti (Fin.castSucc_le_castSucc_iff.mpr ij)
    obtain ⟨Q,ho,C,D⟩ := even_flat_completion h v p a
    apply extend_bound (by omega) u pos anti Q ho C
    intro i
    convert D i using 1
    congr 2
    push_cast
    field_simp
    ring

end VolumePaper.FixedEnd.PairLocal

