import VolumePaper.PairEndDirectCompactIntegration
import VolumePaper.PairEndFiniteNewtonEncoding

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem normalized_relative_newton {m : ℕ} (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1) (U : ℝ)
    (hU : elementary (spectralTail v) 2≤U) (U1 : U≤1) :
    let p := spectralPoint v
    let u := elementary (spectralTail v) 2
    let R := (p.b+U)/(p.b+u)
    let L := p.h*(1+u/p.b)/(1+p.b)
    y v 2*R≤3*((p.b+U)/(1+p.b))*((1+2*L/3)/(1+L)) ∧ y v 2*R≤3 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  let R := (p.b+U)/(p.b+u)
  let L := p.h*(1+u/p.b)/(1+p.b)
  let i₀ := (0:Fin 2).castAdd (m+2)
  let i₁ := (1:Fin 2).castAdd (m+2)
  let f : Fin (m+2) ↪ Fin (2+(m+2)) := Fin.natAddEmb 2
  have eq : (univ.erase i₀).erase i₁ = univ.map f := by
    ext a
    rw [mem_map,mem_erase,mem_erase]
    constructor
    · rintro ⟨a1,a0,_⟩
      have e0 : a.val≠0 := fun h => a0 (Fin.ext h)
      have e1 : a.val≠1 := fun h => a1 (Fin.ext h)
      refine ⟨⟨a.val-2,by have e := a.isLt;omega⟩,mem_univ _,Fin.ext ?_⟩
      change 2+(a.val-2)=a.val
      omega
    · rintro ⟨j,_,rfl⟩
      refine ⟨?_,?_,mem_univ _⟩ <;> intro h
      · have e := congrArg Fin.val h
        change 2+j.val=1 at e
        omega
      · have e := congrArg Fin.val h
        change 2+j.val=0 at e
        omega
  have mp : ∑j∈(univ.erase i₀).erase i₁,v j=1 := by rw [eq,sum_map];exact mass
  have ep : espOn v ((univ.erase i₀).erase i₁) 2=u := by
    unfold espOn u elementary
    rw [eq,powersetCard_map,sum_map]
    apply sum_congr rfl
    intro a _
    change (∏i∈a.map f,v i)=_
    rw [prod_map]
    rfl
  have h := physical_relative_pair_mean v vp i₀ i₁
    (by intro eq; have e := congrArg Fin.val eq;change (0:ℕ)=1 at e;omega) mp
  dsimp only at h
  rw [ep] at h
  obtain ⟨u0,uu,_,_,_⟩ := physical_spectral_point_moments v vp ord mass
  have b0 : 0<p.b := vp _
  have up : 0<p.b+u := add_pos_of_pos_of_nonneg b0 u0
  have Lp : 0≤(p.b+u)/(v i₀*(1+p.b)) :=
    div_nonneg up.le (mul_nonneg (vp i₀).le (by linarith only [b0]))
  have ae : (p.b+u)/(v i₀*(1+p.b))=L := by
    change (p.b+u)/(v i₀*(1+p.b))=(p.b/v i₀)*(1+u/p.b)/(1+p.b)
    field_simp [(vp i₀).ne',b0.ne',show 1+p.b≠0 by linarith only [b0]]
  have ff {d : ℝ} : min ((1+2*((p.b+u)/(v i₀*(1+p.b)))/3)/(1+(p.b+u)/(v i₀*(1+p.b)))) d≤(1+2*L/3)/(1+L) := by rw [ae];exact min_le_left _ _
  have yU : y v 2≤3*(p.b+u)/(1+p.b)*((1+2*L/3)/(1+L)) :=
    h.trans (mul_le_mul_of_nonneg_left ff (by positivity))
  have R0 : 0≤R := div_nonneg (add_nonneg b0.le (u0.trans hU)) up.le
  have eqf : 3*(p.b+u)/(1+p.b)*((1+2*L/3)/(1+L))*R =
      3*((p.b+U)/(1+p.b))*((1+2*L/3)/(1+L)) := by
    dsimp only [R]
    field_simp [up.ne',show 1+p.b≠0 by linarith only [b0]] <;> ring
  have first := (mul_le_mul_of_nonneg_right yU R0).trans_eq eqf
  have L0 : 0≤L := ae ▸ Lp
  suffices c : 3*((p.b+U)/(1+p.b))*((1+2*L/3)/(1+L))≤3 from ⟨first,first.trans c⟩
  have f1 := (div_le_one (show 0<1+L by positivity)).mpr (show 1+2*L/3≤1+L by linarith only [L0])
  have b1 := (div_le_one (show 0<1+p.b by positivity)).mpr (show p.b+U≤1+p.b by linarith only [U1])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (by norm_num : (0:ℝ)≤3)) (by positivity)).trans (by nlinarith only [f1])

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
