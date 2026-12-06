import VolumePaper.PairEndFiniteCompactPhysicalBounds
import VolumePaper.PairEndDirectPointPhysical
import VolumePaper.PairEndDirectCompactIntegration

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.PairEnd VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem sorted_finite_bounds {m d : ℕ} (d2 : 2≤d) (size : m≤d) (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (B : Box) (dom : boxDomain B)
    (mass : ∑i,spectralTail v i=1) (box : inside B (spectralPoint v))
    (denPos : 0<md B.b1 (B.b1+S)+md B.h0 (B.b1+(moments (d+2) B).lower)) :
    let b := (spectralPoint v).b
    let U := finiteU d (spectralPoint v).a (spectralPoint v).j
    let u := elementary (spectralTail v) 2
    let q := moments (d+2) B
    y v 2≤3*realUnit (absoluteQuot B q) ∧ y v 2*((b+U)/(b+u))≤realUnit (relativeQuot B q) ∧
      u≤U ∧ realUnit q.lower≤U ∧ U≤1 := by
  classical
  let p : Fin 4↪Fin (2+(m+2)) := Fin.castLEEmb (by omega)
  let f : Fin (m+2)↪Fin (2+(m+2)) := ⟨fun i => i.natAdd 2,by
    intro i j e
    apply Fin.ext
    have h := congrArg Fin.val e
    change 2+i.val=2+j.val at h
    omega⟩
  have tail : (univ.erase (p 0)).erase (p 1)=univ.map f := by
    ext i
    rw [mem_map]
    constructor
    · intro h
      have h1 := (mem_erase.mp h).1
      have h0 := (mem_erase.mp (mem_erase.mp h).2).1
      have h1' : i.val≠1 := fun h => h1 (Fin.ext h)
      have h0' : i.val≠0 := fun h => h0 (Fin.ext h)
      refine ⟨⟨i.val-2,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change 2+(i.val-2)=i.val
      omega
    · rintro ⟨j,_,rfl⟩
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩ <;> intro h
      · have e := congrArg Fin.val h
        change 2+j.val=1 at e
        omega
      · have e := congrArg Fin.val h
        change 2+j.val=0 at e
        omega
  have mass' : ∑ i∈(univ.erase (p 0)).erase (p 1),v i=1 := by
    rw [tail,sum_map]; exact mass
  have mom : espOn v ((univ.erase (p 0)).erase (p 1)) 2 =
      elementary (fun i : Fin (m+2) => v (i.natAdd 2)) 2 := by
    unfold espOn elementary
    rw [tail,powersetCard_map,sum_map]
    apply sum_congr rfl
    intro I _
    change (∏ i∈I.map f,v i)=_
    rw [prod_map]
    rfl
  have rest : ∀ i∈((((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)),v i≤v (p 3) := by
    intro i hi
    have h2 := (mem_erase.mp (mem_erase.mp hi).2).1
    have h1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).1
    have h0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).2).1
    apply ord
    change (3 : ℕ) ≤ i.val
    by_contra! e
    have q0 : i.val≠0 := fun a => h0 (Fin.ext a)
    have q1 : i.val≠1 := fun a => h1 (Fin.ext a)
    have q2 : i.val≠2 := fun a => h2 (Fin.ext a)
    omega
  let s := (univ.erase (p 0)).erase (p 1)
  have hi : p 2∈s := by simp [s,p.injective.eq_iff,show (2:Fin 4)≠1 by decide]
  have hj : p 3∈s.erase (p 2) := by simp [s,p.injective.eq_iff,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  have sc : s.card=m+2 := by dsimp only [s];rw [tail];simp
  have jc : ((s.erase (p 2)).erase (p 3)).card=m := by rw [card_erase_of_mem hj,card_erase_of_mem hi,sc];omega
  have bounds := finite_physical_encodings (by omega) v vp p B d d2 (by rw [jc];exact_mod_cast size) mass'
    (ord (show p 0≤p 1 by change (0:ℕ)≤1;omega))
    (ord (show p 2≤p 3 by change (2:ℕ)≤3;omega))
    (ord (show p 1≤p 2 by change (1:ℕ)≤2;omega)) rest dom box denPos
  dsimp only at bounds
  rw [mom] at bounds
  exact bounds

theorem block_target_budget (N : ℕ) (np : 0<N) (z : ℤ) (scale divisor : ℕ)
    (dn : 0<divisor) (relation : scale*divisor=9) (Y : ℝ) (yp : 0≤Y) (upper : Y≤scale*realUnit z) :
    (7/9+2/(9*(N:ℝ)))*Y+1/1000000≤realUnit (updiv (mu (blockFactor N) z) divisor+1000) := by
  have rp : (0:ℝ)<N := by exact_mod_cast np
  have sc : (0:ℝ)<scale := by exact_mod_cast (show 0<scale by nlinarith only [relation])
  have dp : (0:ℝ)<divisor := by exact_mod_cast dn
  have val : (scale:ℝ)*divisor=9 := by exact_mod_cast relation
  have z0 : 0≤realUnit z := by by_contra! bad;linarith only [upper,yp,mul_neg_of_pos_of_neg sc bad]
  have C := rounded_divisor_upper S np
  rw [realUnit_scale] at C
  have ce : 7+2/(N:ℝ)≤realUnit (blockFactor N) := by
    simp only [blockFactor,realUnit_add,unit_int_multiple,realUnit_scale,Int.cast_ofNat,mul_one]
    rw [show (2:ℝ)/N=2*(1/N) by ring]
    linarith only [C]
  have step := (mul_le_mul_of_nonneg_right ce z0).trans (rounded_product_upper (blockFactor N) z)
  have out := (div_le_div_of_nonneg_right step dp.le).trans (rounded_divisor_upper _ dn)
  have factor : (7/9+2/(9*(N:ℝ)))*((scale:ℝ)*realUnit z)=(7+2/N)*realUnit z/divisor := by
    field_simp [rp.ne',dp.ne']
    nlinarith only [congrArg (fun w:ℝ => (7*N+2)*realUnit z*w) val]
  have comp := (mul_le_mul_of_nonneg_left upper (show 0≤7/9+2/(9*(N:ℝ)) by positivity)).trans
    (factor.le.trans out)
  rw [realUnit_add,show realUnit (1000:ℤ)=1/1000000 by norm_num [S,realUnit]]
  exact add_le_add_left comp _

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

