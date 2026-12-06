import VolumePaper.MultiEndDirectSingletonNoise
import VolumePaper.MultiEndGroupObservations

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

noncomputable section

def directGate {α : Type*} {p : ℕ} (g : α→Option (Fin p)) (l : α→ℝ) : Matrix α (Fin p) ℝ :=
  fun x j=>if g x=some j then l x else 0

theorem direct_gate_eval {α β : Type*} {p : ℕ} (g : α→Option (Fin p)) (l : α→ℝ)
    (R : Matrix (Fin p) β ℝ) (x : α) (k : β) :
    (directGate g l*R) x k=(g x).elim 0 (fun j=>l x*R j k) := by
  cases h:g x with
  | none => simp [directGate,Matrix.mul_apply,h]
  | some v => simp [directGate,Matrix.mul_apply,h,ite_mul,eq_comm]

theorem direct_single_eval {α β : Type*} [DecidableEq α] {q : ℕ} (f : Fin q ↪ α)
    (l : Fin q→ℝ) (R : Matrix (Fin q) β ℝ) (j : Fin q) (k : β) :
    (directSingleGate f l*R) (f j) k=l j*R j k := by
  simp [directSingleGate,Matrix.mul_apply,f.injective.eq_iff,ite_mul,eq_comm]

theorem direct_single_absent {α β : Type*} [DecidableEq α] {q : ℕ} (f : Fin q ↪ α)
    (l : Fin q→ℝ) (R : Matrix (Fin q) β ℝ) (x : α) (no : x∉Set.range f) (k : β) :
    (directSingleGate f l*R) x k=0 := by
  have miss j : x≠f j := fun h=>no ⟨j,h.symm⟩
  simp [directSingleGate,Matrix.mul_apply,miss]

def directLabel {N : ℕ} (E : Finset (Fin N)) (i : Fin E.card) := (E.equivFin.symm i).val

structure DirectRows {α : Type*} [Fintype α] (A : Finset α) {N : ℕ} (src : α→Fin N) where
  E : Finset (Fin N)
  J : Finset (Fin N)
  dis : Disjoint E J
  covers : E∪J=A.image src
  count : 2*E.card+J.card≤A.card
  obs : Fin J.card ↪ α
  rows : ∀i,obs i∈A ∧ src (obs i)=directLabel J i
  unique : ∀i,∀x∈A,src x=directLabel J i → x=obs i
  rest : ∀x∈A,x∉Set.range obs → src x∈E

theorem direct_rows_exist {α : Type*} [Fintype α] (A : Finset α) {N : ℕ} (src : α→Fin N) :
    Nonempty (DirectRows A src) := by
  obtain ⟨E,J,dis,cov,cnt,obs,row,one,other⟩ := split_group_observations A src
  exact ⟨⟨E,J,dis,cov,cnt,obs,row,one,other⟩⟩

def DirectRows.code {α : Type*} [Fintype α] {A : Finset α} {N h : ℕ} {src : α→Fin N}
    (P : DirectRows A src) (tag : α→Fin h) (x : α) : Option (Fin (P.E.card*h)) :=
  if hit:src x∈P.E then some (finProdFinEquiv (P.E.equivFin ⟨src x,hit⟩,tag x)) else none

def DirectRows.freeRows {α β : Type*} [Fintype α] {A : Finset α} {N h : ℕ} {src : α→Fin N}
    (P : DirectRows A src) (F : Fin N→Fin h→β→ℝ) : Matrix (Fin (P.E.card*h)) β ℝ :=
  fun t k => F (directLabel P.E (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 k

/-- Every original physical row splits into its unique singleton row or one
of h possible subtype rows on a repeated group. Slots outside the active
block have zero load. -/
theorem DirectRows.factor {α β : Type*} [Fintype α] [DecidableEq α] {A : Finset α}
    {N h : ℕ} {src : α→Fin N} (P : DirectRows A src) (tag : α→Fin h) (l : α→ℝ)
    (outside : ∀x,x∉A → l x=0) (F : Fin N→Fin h→β→ℝ) :
    let J : Matrix (Fin P.J.card) β ℝ := fun i k=>F (directLabel P.J i) (tag (P.obs i)) k
    (fun x k=>l x*F (src x) (tag x) k : Matrix α β ℝ)=
      directSingleGate P.obs (fun i=>l (P.obs i))*J+directGate (P.code tag) l*P.freeRows F := by
  ext x k
  rw [Matrix.add_apply,direct_gate_eval]
  by_cases rep : x∈Set.range P.obs
  · obtain ⟨i,rfl⟩ := rep
    have bad : src (P.obs i)∉P.E := by
      rw [(P.rows i).2];exact fun he=> disjoint_left.mp P.dis he (P.J.equivFin.symm i).property
    have no : directLabel P.J i∉P.E := (P.rows i).2 ▸ bad
    simp [DirectRows.code,no,direct_single_eval,(P.rows i).2]
  · rw [direct_single_absent _ _ _ _ rep,zero_add]
    by_cases hit : src x∈P.E
    · simp only [DirectRows.code,dif_pos hit,Option.elim_some,DirectRows.freeRows,Equiv.symm_apply_apply,directLabel]
    · have miss : x∉A := fun m=>hit (P.rest x m rep)
      simp [DirectRows.code,hit,outside x miss]

theorem direct_repeated_kernel {α : Type*} [Fintype α] {A : Finset α} {N h r v : ℕ}
    {src : α→Fin N} (P : DirectRows A src) (U : RMat N r) (V : RMat r v)
    (kill : (U.submatrix (directLabel P.E) id)*V=0) :
    P.freeRows (fun g (_:Fin h) k=>U g k)*V=0 := by
  ext t k
  exact congrFun (congrFun kill (finProdFinEquiv.symm t).1) k

end
end VolumePaper.MultiEnd


