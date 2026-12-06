import VolumePaper.PairEndDirectThreeSeparated
import VolumePaper.FixedEndDirectOriginal
import VolumePaper.UniversalTheorem

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.FixedEnd VolumePaper.PairTail
open scoped BigOperators
noncomputable section

theorem third_head_padding {a m : ℕ} (v : Fin (a+(3+(m+1)))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v)
    (compact : ∀ {r : ℕ} (w : Fin (2+(r+1))→ℝ), (∀i,0<w i) → Antitone w →
      w ((1 : Fin 2).castAdd (r+1))≤14*(∑j : Fin (r+1),w (j.natAdd 2)) → 39/50≤rho w 2) :
    (117/50)/((a:ℝ)+4)≤rho v (a+3) := by
  let S := ∑j : Fin (m+1),v ((j.natAdd 3).natAdd a)
  let b := v (((Fin.last 2).castAdd (m+1)).natAdd a)
  by_cases large : 14*S≤b
  · exact (div_le_div_of_nonneg_right (by norm_num : (117:ℝ)/50≤5/2) (by positivity)).trans
      (separated_all_counts a m v vp ord large)
  · let e : (a+1)+(2+(m+1))=a+(3+(m+1)) := by omega
    let w := v ∘ Fin.cast e
    let t := fun j : Fin (2+(m+1)) => w (j.natAdd (a+1))
    have htail (j : Fin (m+1)) : t (j.natAdd 2)=v ((j.natAdd 3).natAdd a) := by
      apply congrArg v
      apply Fin.ext
      simp [t,w,Fin.val_natAdd]
      omega
    have hb : t ((1 : Fin 2).castAdd (m+1))=b := by
      apply congrArg v
      apply Fin.ext
      simp [Fin.val_natAdd]
    have tail : ∑j : Fin (m+1),t (j.natAdd 2)=S := by simp only [htail,S]
    have lo := compact t (fun _ => vp _) (fun i j h => ord (by
      change (a+1)+i.val≤(a+1)+j.val
      exact Nat.add_le_add_left h _)) (by rw [hb,tail]; exact le_of_not_ge large)
    have po : Antitone w := fun _ _ h => ord h
    have pad := sorted_rho_padding (a+1) (2+(m+1)) 2 (by omega) w (fun _ => vp _) po
    norm_num at pad
    change (3/((a:ℝ)+1+2+1))*rho t 2≤rho w ((a+1)+2) at pad
    rw [show (a+1)+2=a+3 by omega] at pad
    have eq : rho w (a+3)=rho v (a+3) := by
      change rho (v ∘ Fin.cast e) (a+3)=_
      exact (show ∀ {n m : ℕ} (h : n=m) (f : Fin m→ℝ) (k : ℕ),rho (f ∘ Fin.cast h) k=rho f k by
        intro n m h f k; subst m; rfl) e v _
    rw [eq] at pad
    have nn : 0≤(3:ℝ)/((a:ℝ)+1+2+1) := by positivity
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left lo nn).trans pad)
    rw [show (a:ℝ)+1+2+1=a+4 by ring]
    ring_nf
    exact le_rfl

#print axioms third_head_padding

theorem all_count_pair_padding {n k : ℕ} (k2 : 2≤k) (kn : k<n)
    (v : Fin n→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (pair : ∀ {r : ℕ} (w : Fin (2+(r+1))→ℝ), (∀i,0<w i) → Antitone w → 7/9≤rho w 2) :
    (7/3)/((k:ℝ)+1)≤rho v k := by
  let a := k-2
  let m := n-k-1
  let e : a+(2+(m+1))=n := by dsimp [a,m]; omega
  let w := v ∘ Fin.cast e
  let t := fun i : Fin (2+(m+1)) => w (i.natAdd a)
  have po : Antitone w := fun _ _ h => ord h
  have lo := pair t (fun _ => vp _) (fun i j h => po (Nat.add_le_add_left h a))
  have pad := sorted_rho_padding a (2+(m+1)) 2 (by omega) w (fun _ => vp _) po
  have ka : a+2=k := by dsimp [a]; omega
  have kc : (a:ℝ)+2=(k:ℝ) := by exact_mod_cast ka
  have eq : rho w k=rho v k := by
    exact (show ∀ {u z : ℕ} (h : u=z) (f : Fin z→ℝ),rho (f ∘ Fin.cast h) k=rho f k by
      intro u z h f; subst z; rfl) e v
  norm_num at pad
  change (3/((a:ℝ)+2+1))*rho t 2≤rho w (a+2) at pad
  rw [ka,eq,kc] at pad
  exact (show (7/3)/((k:ℝ)+1)=(3/((k:ℝ)+1))*(7/9) by ring).le.trans
    ((mul_le_mul_of_nonneg_left lo (by positivity)).trans pad)

/-- Complete numbered statement once the two verified physical pair
endpoints are instantiated. The head and tail retain the original labels. -/
theorem three_head_from_pair {n k : ℕ} (k2 : 2≤k) (kn : k<n)
    (v : Fin n→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (pair : ∀ {r : ℕ} (w : Fin (2+(r+1))→ℝ), (∀i,0<w i) → Antitone w → 7/9≤rho w 2)
    (compact : ∀ {r : ℕ} (w : Fin (2+(r+1))→ℝ), (∀i,0<w i) → Antitone w →
      w ((1 : Fin 2).castAdd (r+1))≤14*(∑j : Fin (r+1),w (j.natAdd 2)) → 39/50≤rho w 2) :
    max (7/3) ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k ∧
    (3≤k → max (117/50) ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k) ∧
    (3≤k → 14*(∑i,if k ≤ i.val then v i else 0)≤v ⟨k-1,by omega⟩ →
      max (5/2) ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k) := by
  have cod := universal.2.2.2.2 (by omega : 1≤k) kn v vp ord
  have cd : ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k :=
    (div_le_div_of_nonneg_right (le_max_right 2 _) (by positivity)).trans cod
  have join (c : ℝ) (h : c/((k:ℝ)+1)≤rho v k) :
      max c ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k := by
    rw [←max_div_div_right (by positivity : (0:ℝ)≤(k:ℝ)+1)]
    exact max_le h cd
  refine ⟨join _ (all_count_pair_padding k2 kn v vp ord pair),?_,?_⟩
  all_goals
    intro k3
    let a := k-3
    let m := n-k-1
    let e : a+(3+(m+1))=n := by dsimp [a,m]; omega
    let w := v ∘ Fin.cast e
    have wo : Antitone w := fun _ _ h => ord h
    have wp i : 0<w i := vp _
    have ka : a+3=k := by dsimp [a]; omega
    have kc : (a:ℝ)+4=(k:ℝ)+1 := by
      have ka' : (a:ℝ)+3=(k:ℝ) := by exact_mod_cast ka
      linarith only [ka']
    have eq : rho w (a+3)=rho v k := by
      rw [ka]
      exact (show ∀ {u z : ℕ} (h : u=z) (f : Fin z→ℝ),rho (f ∘ Fin.cast h) k=rho f k by
        intro u z h f; subst z; rfl) e v
  · apply join
    rw [←kc,←eq]
    exact third_head_padding w wp wo compact
  · intro large
    apply join
    rw [←kc,←eq]
    apply separated_all_counts a m w wp wo
    have head : w (((Fin.last 2).castAdd (m+1)).natAdd a)=v ⟨k-1,by omega⟩ := by
      apply congrArg v
      apply Fin.ext
      change a+2=k-1
      omega
    rw [head]
    convert large using 2
    let f : Fin (m+1) ↪ Fin n := ⟨fun j => Fin.cast e ((j.natAdd 3).natAdd a),fun i j h => by
      apply Fin.ext
      have E := congrArg Fin.val h
      change a+(3+i.val)=a+(3+j.val) at E
      omega⟩
    have same : (univ : Finset (Fin (m+1))).map f=univ.filter (fun i : Fin n => k ≤ i.val) := by
      ext i
      rw [mem_map,mem_filter]
      constructor
      · rintro ⟨j,_,rfl⟩
        exact ⟨mem_univ _,by change k≤a+(3+j.val); omega⟩
      · rintro ⟨_,J⟩
        refine ⟨⟨i.val-k,by have hi := i.isLt; dsimp [m]; omega⟩,mem_univ _,Fin.ext ?_⟩
        change a+(3+(i.val-k))=i.val
        omega
    rw [←sum_filter,←same,sum_map]
    rfl

#print axioms three_head_from_pair
end
end VolumePaper.PairEnd
