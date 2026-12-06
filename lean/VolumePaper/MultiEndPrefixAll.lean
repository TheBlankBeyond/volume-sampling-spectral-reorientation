import VolumePaper.MultiEndHeadBudget
import VolumePaper.MultiEndNormalize

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

private theorem cast_spectrum {n n' k : ℕ} (h : n=n') (v : Fin n' → ℝ) :
    x (v ∘ finCongr h) k=x v k ∧ elementary (v ∘ finCongr h) k=elementary v k := by
  subst n'
  exact ⟨rfl,rfl⟩

/-- Apply the finite small-count floor to every physical prefix of the
given ordered spectrum and derive M5 with explicit constants, preserving
the head budget and arbitrary ambient dimension. -/
theorem uniform_prefix_quantiles_constant {D : ℝ} (hD : 0<D) {k m b : ℕ} (hk : 0<k) (hb : b=min k m) (bp : 0<b)
    (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    (norm : elementary v (k+1)=elementary v k) {A M : ℝ} (hA : 0<A)
    (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤M)
    (budget : x v k≤A*((k:ℝ)+1)/Real.sqrt b) (large : (2*D)*A*M≤Real.sqrt b)
    (floor : ∀{n j : ℕ},0<j → j<n → ∀z : Fin n → ℝ,(∀i,0<z i) →
      1/(D*Real.sqrt (min j (n-j):ℕ)) ≤ rho z j) :
    ∀j : Fin m,j.val<b → v (j.natAdd k) ≤ (2*D)*A*(2*M+1)/Real.sqrt ((b:ℝ)*(j.val+1:ℕ)) := by
  intro j hj
  let t := j.val+1
  let u := m-t
  have tp : 0<t := Nat.succ_pos _
  have tb : t≤b := hj
  have bk : b≤k := hb ▸ min_le_left _ _
  have tm : t≤m := j.isLt
  have e : (k+t)+u=k+m := by dsimp [u]; omega
  let w := v ∘ finCongr e
  have hw i : 0<w i := hv _
  have wn : elementary w (k+1)=elementary w k := ((cast_spectrum (k:=k+1) e v).2).trans
    (norm.trans (cast_spectrum (k:=k) e v).2.symm)
  let val := v (j.natAdd k)
  have hmin (i : Fin (k+t)) : val≤w (i.castAdd u) := by
    apply hs
    change i.val≤k+j.val
    have bnd := i.isLt
    dsimp only [t] at bnd
    omega
  have fl := floor hk (by omega : k<k+t) (fun i : Fin (k+t) => w (i.castAdd u)) (fun _=>hw _)
  rw [show min k (k+t-k)=t by omega] at fl
  have raw := prefix_floor_to_quantile_constant hD hk tp bp w hw wn A val hA (hv _) hmin
    (((cast_spectrum (k:=k) e v).1).le.trans budget) fl
  let V := ∑i : Fin k,1/(1+v (i.castAdd m))
  have aligned (i : Fin k) : w ((i.castAdd t).castAdd u) = v (i.castAdd m) := rfl
  simp only [aligned] at raw
  change val*(Real.sqrt ((b:ℝ)*t)/(D*A)-V)≤2*V+1 at raw
  exact uniform_tail_quantile_constant hD hA (by exact_mod_cast bp) (by exact_mod_cast (show 1≤t by omega))
    (hv _).le head large raw

theorem uniform_prefix_quantiles {k m b : ℕ} (hk : 0<k) (hb : b=min k m) (bp : 0<b)
    (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    (norm : elementary v (k+1)=elementary v k) {A M : ℝ} (hA : 0<A)
    (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤M)
    (budget : x v k≤A*((k:ℝ)+1)/Real.sqrt b) (large : 4000*A*M≤Real.sqrt b)
    (floor : ∀{n j : ℕ},0<j → j<n → ∀z : Fin n → ℝ,(∀i,0<z i) →
      1/(2000*Real.sqrt (min j (n-j):ℕ)) ≤ rho z j) :
    ∀j : Fin m,j.val<b → v (j.natAdd k) ≤ 4000*A*(2*M+1)/Real.sqrt ((b:ℝ)*(j.val+1:ℕ)) :=
  by
    have e : (2:ℝ)*2000=4000 := by norm_num
    simpa only [e] using uniform_prefix_quantiles_constant (by norm_num : (0:ℝ)<2000)
      hk hb bp v hv hs norm hA head budget (by rwa [e]) floor

#print axioms uniform_prefix_quantiles
end VolumePaper.MultiEnd
