import VolumePaper.FixedEndTransfer
import VolumePaper.MeanLimit
import VolumePaper.UniversalInfimum

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.SpikeEnd
open scoped BigOperators Topology Classical
noncomputable section

/-- Coefficient of z^k in exp(z) times the finite head product. -/
def trialCoefficient {r : ℕ} (a : Fin r → ℝ) (k : ℕ) : ℝ :=
  ∑ j∈(range (r+1)).filter (fun j => j≤k), elementary a j*((k-j).factorial:ℝ)⁻¹

theorem trial_coefficient_reciprocal {r : ℕ} (a : Fin r → ℝ) (ha : ∀ j,a j≠0) (k : ℕ) :
    trialCoefficient a k=(∏ j,a j)*spikeCoefficient (fun j => (a j)⁻¹) k := by
  unfold trialCoefficient spikeCoefficient
  rw [mul_sum]
  symm
  apply sum_bij (fun j _ => r-j)
  · intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  · intro i hi j hj e
    simp only [mem_filter,mem_range] at hi hj
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    exact ⟨r-j,by simp only [mem_filter,mem_range]; omega,by omega⟩
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    rw [elementary_reciprocal (by omega) a ha,show k+j-r=k-(r-j) by omega]
    have nz : (∏ j,a j)≠0 := prod_ne_zero_iff.mpr (fun j _ => ha j)
    field_simp

def directTrial {r : ℕ} (a : Fin r → ℝ) (k : ℕ) : ℝ :=
  (1+(extendedDesign k (diagonal (fun j => (a j)⁻¹))).toReal)*trialCoefficient a k/
    (((k:ℝ)+1)*trialCoefficient a (k+1))

def positiveFlatTrial {r : ℕ} (a : Fin r → ℝ) (b : ℕ) (j : Fin (r+b)) : ℝ :=
  if h : j.val<r then a ⟨j.val,h⟩ else (b:ℝ)⁻¹

/-- Each strictly positive finite-head direct trial, with total dust mass
one, is realized by its physical spectrum in every sufficiently large
dimension. The unrestricted constants satisfy the resulting upper bound. -/
theorem direct_positive_flat_trial {r k : ℕ} (hr : 0<r) (hk : 0<k)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (hs : Antitone a) :
    ∃ B : ℕ, Tendsto (fun t => rho (positiveFlatTrial a (B+t)) k)
      atTop (𝓝 (directTrial a k)) ∧
      ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,C n k<directTrial a k+ε := by
  let jlast : Fin r := ⟨r-1,by omega⟩
  obtain ⟨b,hb⟩ := exists_nat_gt ((a jlast)⁻¹)
  let B := b+k+1
  let n (i : ℕ) := r+(B+i)
  let ev (i : ℕ) := positiveFlatTrial a (B+i)
  have hN i : r<n i := by dsimp [n,B]; omega
  have hK i : k<n i := by dsimp [n,B]; omega
  have bp (i : ℕ) : (0:ℝ)<((B+i:ℕ):ℝ) := by exact_mod_cast (show 0<B+i by dsimp [B]; omega)
  have evp i j : 0<ev i j := by
    dsimp only [ev,positiveFlatTrial]
    split <;> first | exact ha _ | exact inv_pos.mpr (bp i)
  have small i j : (((B+i:ℕ):ℝ))⁻¹≤a j := by
    apply (inv_le_comm₀ (bp i) (ha j)).mpr
    have ord : j≤jlast := by change j.val≤r-1; omega
    exact ((inv_anti₀ (ha jlast) (hs ord)).trans hb.le).trans (by exact_mod_cast (show b≤B+i by dsimp [B]; omega))
  have order (i) : Antitone (ev i) := by
    intro x y hxy
    have hv : x.val≤y.val := hxy
    dsimp only [ev,positiveFlatTrial]
    split_ifs with hy hx hx
    · exact hs (show (⟨x.val,hx⟩:Fin r)≤⟨y.val,hy⟩ from hv)
    · omega
    · exact small i _
    · rfl
  have mass i : 1=∑ j∈(matchedPositions (Fin.castLEEmb (hN i).le))ᶜ,ev i j := by
    let E := matchedPositions (Fin.castLEEmb (hN i).le)
    have card : Eᶜ.card=B+i := by
      rw [card_compl,Fintype.card_fin]
      simp [E,matchedPositions,n]
    have same (j : Fin (n i)) (hj : j∈Eᶜ) : ev i j=((B+i:ℕ):ℝ)⁻¹ := by
      have nj : ¬j.val<r := fun h => (mem_compl.mp hj) ((mem_initial_heads _ j).mpr h)
      simp [ev,positiveFlatTrial,nj]
    change 1=∑ j∈Eᶜ,ev i j
    rw [sum_congr rfl same,sum_const,card,nsmul_eq_mul,mul_inv_cancel₀ (bp i).ne']
  have hdust : Tendsto (fun i : ℕ => ((B+i:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b,fun j h => by omega⟩)))
  let d j := (a j)⁻¹
  have dpos j : 0<d j := inv_pos.mpr (ha j)
  have hnull : (univ.filter (fun j => d j=0)).card≤k := by simp [fun j => (dpos j).ne']
  obtain ⟨hx,hy⟩ := finite_spike_transfer_ordered hr hk n hN (fun i => (hK i).le) ev evp order
    (fun _ => 1) mass (by simpa [ev,positiveFlatTrial] using hdust) d
    (fun j => by simpa [ev,positiveFlatTrial,j.isLt,d] using
      (tendsto_const_nhds (x:=d j) : Tendsto (fun _ : ℕ => d j) atTop (𝓝 (d j)))) hnull
  have dc (j : ℕ) : 0<spikeCoefficient d j := spikeCoefficient_positive d (fun j => (dpos j).le)
    (by simp [fun j => (dpos j).ne'])
  have lim := hx.div hy (div_pos (mul_pos (by positivity) (dc (k+1))) (dc k)).ne'
  have expr : (1+(extendedDesign k (diagonal d)).toReal)/
      (((k:ℝ)+1)*spikeCoefficient d (k+1)/spikeCoefficient d k)=directTrial a k := by
    rw [directTrial,trial_coefficient_reciprocal a (fun j => (ha j).ne') k,
      trial_coefficient_reciprocal a (fun j => (ha j).ne') (k+1)]
    change (1+_)/(((k:ℝ)+1)*spikeCoefficient d (k+1)/spikeCoefficient d k)=
      (1+_)*((∏ j,a j)*spikeCoefficient d k)/(((k:ℝ)+1)*((∏ j,a j)*spikeCoefficient d (k+1)))
    field_simp [(dc k).ne',(dc (k+1)).ne',(prod_pos (fun j (_:j∈univ) => ha j)).ne']
    simp [d,one_div]
  rw [expr] at lim
  have ll : Tendsto (fun i => rho (ev i) k) atTop (𝓝 (directTrial a k)) := by simpa [rho] using lim
  refine ⟨B,ll,?_⟩
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ll.eventually_lt_const (lt_add_of_pos_right _ hε))
  apply eventually_atTop.mpr
  refine ⟨n M,fun N hN' => ?_⟩
  let t := N-(r+B)
  have heq : n t=N := by dsimp [n] at hN' ⊢; dsimp [t]; omega
  rw [← heq]
  exact (universal_C_le_rho (hK t) (ev t) (evp t)).trans_lt (hM t (by dsimp [n] at hN'; dsimp [t]; omega))

end
end VolumePaper.FixedEnd
