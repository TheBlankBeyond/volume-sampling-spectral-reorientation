import VolumePaper.Deletion
import VolumePaper.DiffuseMean
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Tuple.Sort

namespace VolumePaper.Model
open Finset VolumeGeneral VolumePaper.Diffuse
open scoped BigOperators

private theorem negative_list_esp (l : List ℝ) (i : ℤ) (hi : i<0) : esp l i=0 := by
  induction l generalizing i with
  | nil => simp [esp,ne_of_lt hi]
  | cons x l ih => simp [esp,ih i hi,ih (i-1) (by omega)]

theorem universal_list_esp_labels {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    (l : List ι) (hl : l.Nodup) (k : ℕ) :
    esp (l.map v) k = espOn v l.toFinset k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp [esp,espOn]
    | succ k =>
      simp [esp,espOn,show (∅ : Finset ι).powersetCard (k+1)=∅ from
        powersetCard_eq_empty.mpr (by simp)] <;> omega
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    cases k with
    | zero =>
      have hz : esp (List.map v l) 0=1 := by simpa [espOn] using ih hn 0
      simp [esp,negative_list_esp _ (-1) (by decide),hz,espOn]
    | succ k =>
      simp only [List.map_cons,esp,Nat.cast_succ,add_sub_cancel_right,List.toFinset_cons]
      rw [esp_insert v (by simpa using hx) k,ih hn k,← Nat.cast_succ,ih hn]

theorem universal_esp_ofFn {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    esp (List.ofFn v) k = elementary v k := by
  have h := universal_list_esp_labels v (List.finRange n) (List.nodup_finRange n) k
  have hall : (List.finRange n).toFinset=univ := by ext i; simp
  simpa only [List.ofFn_eq_map,hall,elementary,espOn] using h

theorem universal_elementary_positive {n j : ℕ} (hj : j ≤ n) (v : Fin n → ℝ)
    (hv : ∀ i, 0<v i) : 0 < elementary v j := by
  apply sum_pos (fun I _ => prod_pos (fun i _ => hv i))
  exact powersetCard_nonempty.mpr (by simpa using hj)

theorem universal_y_positive {n j : ℕ} (hj : j<n) (v : Fin n → ℝ)
    (hv : ∀ i, 0<v i) : 0 < y v j :=
  div_pos (mul_pos (by positivity) (universal_elementary_positive (by omega) v hv))
    (universal_elementary_positive hj.le v hv)

/-- The physical adjacent elementary-symmetric quotient only increases when a
leading block is deleted and the degree is reduced by its size. -/
theorem universal_esp_padding (a r s : ℕ) (v : Fin (a+r) → ℝ) (hv : ∀ i, 0≤v i) :
    elementary v (a+s+1)*elementary (fun i : Fin r => v (i.natAdd a)) s ≤
      elementary v (a+s)*elementary (fun i : Fin r => v (i.natAdd a)) (s+1) := by
  let H := List.ofFn (fun i : Fin a => v (i.castAdd r))
  let T := List.ofFn (fun i : Fin r => v (i.natAdd a))
  have hH : ∀ u∈H,0≤u := List.forall_mem_ofFn_iff.mpr (fun i => hv _)
  have hT : ∀ u∈T,0≤u := List.forall_mem_ofFn_iff.mpr (fun i => hv _)
  have h := deletion H T hH hT s (a+s) (by simp [H]; omega)
  have all : H++T=List.ofFn v := by rw [List.ofFn_add]; rfl
  rw [all] at h
  simp only [← universal_esp_ofFn]
  push_cast
  exact h

theorem universal_elementary_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (k : ℕ) : elementary (v ∘ σ) k = elementary v k := by
  classical
  have hall : (univ : Finset (Fin n)).map σ.toEmbedding=univ := by ext i; simp
  unfold elementary
  conv_rhs => rw [← hall,powersetCard_map, sum_map]
  apply sum_congr rfl
  intro I _
  change _ = ∏ i ∈ I.map σ.toEmbedding, v i
  rw [Finset.prod_map]; rfl

end VolumePaper.Model
