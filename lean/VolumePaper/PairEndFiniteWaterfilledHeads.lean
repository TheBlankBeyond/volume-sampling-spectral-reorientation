import VolumePaper.PairEndFiniteWaterfilledMean

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse VolumePaper.Model
noncomputable section

def WaterfilledTail.weights (c : WaterfilledTail) (N : ℕ) : Fin (N+3)→ℝ :=
  Fin.cases c.first (Fin.cases c.second (Fin.cases c.third (fun _ => c.rest)))

theorem waterfilled_admissible (c : WaterfilledTail) (N : ℕ) (dp : 0≤c.rest)
    (df : c.rest≤c.third) (fj : c.third≤c.second) (jx : c.second≤c.first)
    (mass : c.first+c.second+c.third+N*c.rest=1) :
    0≤c.U N ∧ c.U N≤1 ∧ 0≤c.V N ∧ c.V N≤(c.U N)^2 := by
  let w := c.weights N
  have wp (i) : 0≤w i := by
    refine Fin.cases ((dp.trans df).trans (fj.trans jx)) ?_ i
    intro j
    refine Fin.cases ((dp.trans df).trans fj) ?_ j
    intro k
    exact Fin.cases (dp.trans df) (fun _ => dp) k
  have rep (f : ℝ→ℝ) : (∑i,f (w i))=f c.first+f c.second+f c.third+N*f c.rest := by
    simp only [w,WaterfilledTail.weights,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have sm : (∑i,w i)=1 := (rep id).trans mass
  have sq : (∑i,(w i)^2)=c.secondSum N := rep (·^2)
  have cu : (∑i,(w i)^3)=c.thirdSum N := rep (·^3)
  have two := esp_two_moment w univ
  have three := third_symmetric_moment w univ
  rw [sm,sq] at two
  rw [sm,sq,cu] at three
  have U : c.U N=espOn w univ 2 := by dsimp [WaterfilledTail.U];linarith only [two]
  have V : c.V N=espOn w univ 3 := by dsimp [WaterfilledTail.V];linarith only [three]
  have pos (d) : 0≤espOn w univ d := sum_nonneg (fun _ _ => prod_nonneg (fun q _ => wp q))
  have Ucap : c.U N≤1 := by
    dsimp [WaterfilledTail.U,WaterfilledTail.secondSum]
    nlinarith only [sq_nonneg c.first,sq_nonneg c.second,sq_nonneg c.third,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg c.rest)]
  have rel := strengthened_suffix_newton w univ
  rw [sm,←U,←V] at rel
  refine ⟨U ▸ pos _,Ucap,V ▸ pos _,?_⟩
  nlinarith only [rel,sq_nonneg (c.U N)]

theorem physical_waterfilled_heads {r N : ℕ} (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : ∑i : Fin (r+3),v (i.natAdd 2)=1) (N1 : 1≤N) (size : r≤N)
    (a₀ j₀ f₀ : ℝ) (al : a₀≤v ((0:Fin (r+3)).natAdd 2)) (jl : j₀≤v ((1:Fin (r+3)).natAdd 2))
    (fl : f₀≤v ((2:Fin (r+3)).natAdd 2)) (b hi : ℝ) (bb : v ((1:Fin 2).castAdd (r+3))≤b)
    (hp : 0≤hi) (hh : hi≤v ((1:Fin 2).castAdd (r+3))/v ((0:Fin 2).castAdd (r+3))) :
    let c := waterfilledTail N a₀ j₀ f₀
    elementary (fun i : Fin (r+3) => v (i.natAdd 2)) 2≤c.U N ∧
      y v 2≤3*finiteQuot b hi (c.U N) (c.V N) := by
  let w := fun i : Fin (r+3) => v (i.natAdd 2)
  let c := waterfilledTail N a₀ j₀ f₀
  have sz : (r:ℝ)≤N := by exact_mod_cast size
  have n : (1:ℝ)≤N := by exact_mod_cast N1
  obtain ⟨_,_,_,jx,fj,df,dp,unit⟩ := waterfilled_prefixes w (fun _ => (vp _).le)
    (fun _ _ h => ord (Nat.add_le_add_left h _)) mass N n sz a₀ j₀ f₀ al jl fl
  obtain ⟨u0,u1,v0,vv⟩ := waterfilled_admissible c N dp df fj jx unit
  obtain ⟨us,yu⟩ := normalized_waterfilled_upper v vp ord mass N n sz a₀ j₀ f₀ al jl fl
  have head := finite_heads_monotone (vp _) bb hp hh u0 u1 v0 vv
  exact ⟨us,yu.trans (mul_le_mul_of_nonneg_left head (by norm_num))⟩

end
end VolumePaper.PairEnd

