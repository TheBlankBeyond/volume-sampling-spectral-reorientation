import VolumePaper.PairEndFiniteWaterfilled

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse VolumePaper.Model
noncomputable section

def WaterfilledTail.secondSum (c : WaterfilledTail) (N : ℝ) :=
  c.first^2+c.second^2+c.third^2+N*c.rest^2

def WaterfilledTail.thirdSum (c : WaterfilledTail) (N : ℝ) :=
  c.first^3+c.second^3+c.third^3+N*c.rest^3

def WaterfilledTail.U (c : WaterfilledTail) (N : ℝ) := (1-c.secondSum N)/2
def WaterfilledTail.V (c : WaterfilledTail) (N : ℝ) := (1-3*c.secondSum N+2*c.thirdSum N)/6

private theorem sum_tangent {r : ℕ} (w : Fin r→ℝ) (a L : ℝ) :
    (∑i,tangentPoly a L (w i))=a*(∑i,(w i)^3)/3-L*(∑i,(w i)^2)/2 := by
  simp only [tangentPoly,sum_sub_distrib,←sum_div,←mul_sum]

theorem waterfilled_moment_comparison {r : ℕ} (w : Fin (r+3)→ℝ) (wp : ∀i,0≤w i) (ord : Antitone w)
    (mass : ∑i,w i=1) (N : ℝ) (N1 : 1≤N) (size : (r:ℝ)≤N)
    (a j f : ℝ) (al : a≤w 0) (jl : j≤w 1) (fl : f≤w 2) (b H q : ℝ) (b0 : 0≤b)
    (largest : w 0≤b) (heads : 2*b≤H) (q1 : q≤1) :
    let c := waterfilledTail N a j f
    let u := elementary w 2
    let t := elementary w 3
    u≤c.U N ∧ t+(H-q)*u≤c.V N+(H-q)*c.U N := by
  let c := waterfilledTail N a j f
  let u := elementary w 2
  let t := elementary w 3
  let Z := ∑i,(w i)^2
  let W := ∑i,(w i)^3
  have e2 := esp_two_moment w univ
  have e3 := third_symmetric_moment w univ
  rw [mass] at e2 e3
  change 2*u=1^2-Z at e2
  change 6*t=1^3-3*1*Z+2*W at e3
  obtain ⟨x1,x2,x3,jx,fj,df,_,total⟩ := waterfilled_prefixes w wp ord mass N N1 size a j f al jl fl
  have cap (i) : w i≤b := (ord (Fin.zero_le i)).trans largest
  have major (α L : ℝ) (p : 0≤α) (curv : 2*α*b≤L) :
      α*W/3-L*Z/2≤α*c.thirdSum N/3-L*c.secondSum N/2 := by
    have s := three_prefix_tangent w b N c.first c.second c.third c.rest b0 cap size mass (x1.trans largest) jx fj df total x1 x2 x3 α L p curv
    rw [sum_tangent] at s
    apply s.trans_eq
    dsimp only [tangentPoly,WaterfilledTail.thirdSum,WaterfilledTail.secondSum]
    ring
  have sq := major 0 2 (by norm_num) (by norm_num)
  have cubic := major 1 (1+H-q) (by norm_num) (by linarith only [heads,q1])
  change u≤c.U N ∧ t+(H-q)*u≤c.V N+(H-q)*c.U N
  unfold WaterfilledTail.U WaterfilledTail.V
  refine ⟨by linarith only [sq,e2],?_⟩
  nlinarith only [e2,e3,cubic,congrArg (fun x:ℝ => (H-q)*x) e2]

end
end VolumePaper.PairEnd

