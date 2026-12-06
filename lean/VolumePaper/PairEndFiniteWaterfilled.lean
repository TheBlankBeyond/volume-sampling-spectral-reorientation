import VolumePaper.PairEndFiniteTangent

namespace VolumePaper.PairEnd
open Finset
noncomputable section

structure WaterfilledTail where
  first : ℝ
  second : ℝ
  third : ℝ
  rest : ℝ

def waterfilledTail (N a j f : ℝ) : WaterfilledTail :=
  let X := max (max (max a j) f) (1/(N+3))
  let J := max (max j f) ((1-X)/(N+2))
  let F := max f ((1-X-J)/(N+1))
  ⟨X,J,F,(1-X-J-F)/N⟩

theorem waterfilled_prefixes {r : ℕ} (w : Fin (r+3)→ℝ) (wp : ∀i,0≤w i) (ord : Antitone w)
    (mass : ∑i,w i=1) (N : ℝ) (N1 : 1≤N) (size : (r:ℝ)≤N) (a j f : ℝ)
    (al : a≤w 0) (jl : j≤w 1) (fl : f≤w 2) :
    let c := waterfilledTail N a j f
    c.first≤w 0 ∧ c.first+c.second≤w 0+w 1 ∧ c.first+c.second+c.third≤w 0+w 1+w 2 ∧
    c.second≤c.first ∧ c.third≤c.second ∧ c.rest≤c.third ∧ 0≤c.rest ∧
      c.first+c.second+c.third+N*c.rest=1 := by
  let X := max (max (max a j) f) (1/(N+3))
  let J := max (max j f) ((1-X)/(N+2))
  let F := max f ((1-X-J)/(N+1))
  let D := (1-X-J-F)/N
  change X≤w 0 ∧ X+J≤w 0+w 1 ∧ X+J+F≤w 0+w 1+w 2 ∧ J≤X ∧ F≤J ∧ D≤F ∧ 0≤D ∧ X+J+F+N*D=1
  let R (i : Fin r) := w i.succ.succ.succ
  have np : 0<N := by linarith only [N1]
  have p1 : 0<N+1 := by positivity
  have p2 : 0<N+2 := by positivity
  have p3 : 0<N+3 := by positivity
  have o12 : w 1≤w 0 := ord (Fin.zero_le _)
  have o23 : w 2≤w 1 := ord (by change (1:ℕ)≤2;decide)
  have tail : ∑i,R i≤N*w 2 := calc
    _ ≤ ∑_i : Fin r,w 2 := sum_le_sum fun i _ => ord (by change (2:ℕ) ≤ i.val+1+1+1;omega)
    _ = (r:ℝ)*w 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right size (wp _)
  have all : (∑i,w i)=w 0+(w 1+(w 2+∑i,R i)) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ];rfl
  rw [mass] at all
  have tot3 : 1≤w 0+w 1+(N+1)*w 2 := by linarith only [tail,all]
  have tot2 : 1≤w 0+(N+2)*w 1 := by nlinarith only [tot3,mul_le_mul_of_nonneg_left o23 p1.le]
  have tot1 : 1≤(N+3)*w 0 := by nlinarith only [tot2,mul_le_mul_of_nonneg_left o12 p2.le]
  have fl1 := fl.trans o23
  have xle : X≤w 0 := max_le (max_le (max_le al (jl.trans o12)) (fl1.trans o12))
    ((div_le_iff₀ p3).mpr (by linarith only [tot1]))
  have xlo : 1/(N+3)≤X := le_max_right _ _
  have jle : X+J≤w 0+w 1 := by
    dsimp only [J]
    rw [add_max]
    apply max_le
    · exact add_le_add xle (max_le jl fl1)
    · apply le_of_sub_nonneg
      have eq := (div_le_iff₀ p2).mpr (show 1-X≤(w 0+w 1-X)*(N+2) by
        nlinarith only [tot2,mul_nonneg (sub_nonneg.mpr xle) p1.le])
      linarith only [eq]
  have jlo : (1-X)/(N+2)≤J := le_max_right _ _
  have fle : X+J+F≤w 0+w 1+w 2 := by
    dsimp only [F]
    rw [add_max]
    apply max_le
    · exact add_le_add jle fl
    · have eq := (div_le_iff₀ p1).mpr (show 1-X-J≤(w 0+w 1+w 2-X-J)*(N+1) by
        nlinarith only [tot3,mul_nonneg (sub_nonneg.mpr jle) np.le])
      linarith only [eq]
  have flo : (1-X-J)/(N+1)≤F := le_max_right _ _
  have jx : J≤X := max_le (max_le ((le_max_right a j).trans ((le_max_left _ f).trans (le_max_left _ _)))
    ((le_max_right _ f).trans (le_max_left _ _))) ((div_le_iff₀ p2).mpr (by nlinarith only [(div_le_iff₀ p3).mp xlo]))
  have fj : F≤J := max_le ((le_max_right j f).trans (le_max_left _ _)) ((div_le_iff₀ p1).mpr
    (by nlinarith only [(div_le_iff₀ p2).mp jlo]))
  have dz : D≤F := (div_le_iff₀ np).mpr (by nlinarith only [(div_le_iff₀ p1).mp flo])
  have restp := sum_nonneg (s:=univ) (fun (i:Fin r) _ => wp i.succ.succ.succ)
  have dpos : 0≤D := div_nonneg (by dsimp only [R] at all;linarith only [all,fle,restp]) np.le
  refine ⟨xle,jle,fle,jx,fj,dz,dpos,?_⟩
  dsimp only [D];field_simp [np.ne'];ring

end
end VolumePaper.PairEnd

