import VolumePaper.FixedEndPairLocalCore
import VolumePaper.PairEndMoments

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

structure BalancedLayout {k : ℕ} (w : Fin (k+2)→ℝ) where
  d : Fin 3→ℕ
  rows : (Σ g,Fin (d g+1))≃Fin (k+2)
  axes : (Fin 3 ⊕ (Σ g,Fin (d g)))≃Fin (k+2)
  h : ℝ
  P : ℝ
  psum : P+2*h=1
  prob : ∀g,((d g+1:ℕ):ℝ)/((k+2:ℕ):ℝ)=occupancy P h g
  sort : ∀g,Antitone (fun j => w (axes (.inr ⟨g,j⟩)))
  order : (P≥h → w (axes (.inl 0))≤w (axes (.inl 1))) ∧ (P<h → w (axes (.inl 1))≤w (axes (.inl 0)))

namespace BalancedLayout
variable {k : ℕ} {w : Fin (k+2)→ℝ}

def u (L : BalancedLayout w) := w (L.axes (.inl 0))
def v (L : BalancedLayout w) := w (L.axes (.inl 1))
def c (L : BalancedLayout w) := w (L.axes (.inl 2))
def s (L : BalancedLayout w) := L.u+L.v+L.c
def t (L : BalancedLayout w) := 1-L.s
noncomputable def θ (L : BalancedLayout w) := (1+PairEnd.occupancyRoot L.h L.P)/2
def e0 (L : BalancedLayout w) := L.u*L.v+L.u*L.c+L.v*L.c
def p (L : BalancedLayout w) (g : Fin 3) := occupancy L.P L.h g
noncomputable def T (L : BalancedLayout w) (g : Fin 3) := ∑ j : Fin (L.d g),w (L.axes (.inr ⟨g,j⟩))
noncomputable def cap (L : BalancedLayout w) (g : Fin 3) := (1+4/(L.d g:ℝ))*L.T g

theorem signal_labels (L : BalancedLayout w) : (fun g => w (L.axes (.inl g)))=![L.u,L.v,L.c] := by
  funext i
  fin_cases i <;> rfl

theorem total_piles (L : BalancedLayout w) (norm : ∑i,w i=1) : (∑i,L.T i)=L.t := by
  rw [←L.axes.sum_comp,Fintype.sum_sum_type,Fintype.sum_sigma] at norm
  simp only [Fin.sum_univ_three] at norm ⊢
  dsimp [T,t,s,u,v,c]
  linarith only [norm]

theorem reserve_elementary (L : BalancedLayout w) (wp : ∀i,0≤w i) (norm : ∑i,w i=1) :
    L.e0+L.s*L.t≤elementary w 2 := by
  let z (i : Σ g,Fin (L.d g)) := w (L.axes (.inr i))
  have tot : (∑i,z i)=L.t := by rw [Fintype.sum_sigma]; exact L.total_piles norm
  have each (i) : z i≤L.t := tot ▸ single_le_sum (fun j _ => wp (L.axes (.inr j))) (mem_univ i)
  have sq : (∑i,(z i)^2)≤L.t^2 := by
    have b := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (each i) (wp (L.axes (.inr i))))
    change (∑i,z i*z i)≤∑i,z i*L.t at b
    simpa only [sq,←sum_mul,tot] using b
  have full := PairEnd.esp_two_moment w univ
  change 2*elementary w 2=(∑i,w i)^2-∑i,(w i)^2 at full
  have squares : (∑i,(w i)^2)=L.u^2+L.v^2+L.c^2+∑i,(z i)^2 := by
    rw [←L.axes.sum_comp,Fintype.sum_sum_type,Fin.sum_univ_three]
    rfl
  rw [norm,squares] at full
  dsimp [e0,t,s] at sq ⊢
  nlinarith only [sq,full]

end BalancedLayout
end VolumePaper.FixedEnd.PairLocal

