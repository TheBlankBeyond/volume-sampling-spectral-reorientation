import VolumePaper.MultiEndFlatHaarPhysical
import VolumePaper.MultiEndOmissionProbabilityScales

namespace VolumePaper.MultiEnd
open Matrix Finset Real Filter VolumePaper.Model
open scoped BigOperators Topology

/-- The original prescribed-spectrum game along a growing grouped omission
sequence. All Haar probabilities and orientation choices have been eliminated. -/
theorem original_flat_omission_sequence {k m N : ℕ→ℕ}
    (v : (n : ℕ)→Fin (k n+m n)→ℝ) (vp : ∀n i,0<v n i)
    (P : (n : ℕ)→Finset (Fin (k n+m n)))
    (fit : ∀ᶠn in atTop,(P n).card≤N n) {g h β δ : ℝ} (gt : 1<g) (hp : 0<h) (below : h<aspectCoefficient g)
    (del : 0<δ) (ds : δ<1) (bp : 0<β) (grow : Tendsto (fun n=>(P n).card) atTop atTop)
    (aspect : Tendsto (fun n=>(N n:ℝ)/(P n).card) atTop (𝓝 g))
    {a c D₀ D u M S Sw : ℕ→ℝ} (up : ∀ᶠn in atTop,0<u n) (zero : Tendsto u atTop (𝓝 0))
    (broad : Tendsto (fun n=>u n*sqrt (P n).card) atTop atTop) (mp : ∀ᶠn in atTop,0<M n)
    (effective : ∀ᶠn in atTop,β*((P n).card:ℝ)≤(∑i∈P n,min (v n i) (M n))/M n)
    (original : ∀ᶠn in atTop,0<m n ∧ 0<N n ∧ N n<k n+m n ∧ m n≤(P n).card ∧
      elementary (v n) (k n+1)=elementary (v n) (k n))
    (scales : ∀ᶠn in atTop,0<a n ∧ 0≤c n ∧ 0<D₀ n ∧ D₀ n≤D n ∧ 0<S n ∧
      (∀i∉P n,(v n i)⁻¹≤c n) ∧ (∑i∈(P n)ᶜ,(v n i)⁻¹)≤Sw n ∧
      a n≤(N n:ℝ)*(((k n+m n-N n)/N n+1:ℕ):ℝ) ∧
      (N n:ℝ)*c n+2*(Sw n+N n*c n)≤D₀ n ∧ D n*M n≤u n) :
    ∀ᶠn in atTop,(a n/((k n:ℝ)+1))/(1+2*D₀ n/D n)*
      (((1-δ)*((∑i∈P n,min (v n i) (M n))/S n)*h)*(sqrt (m n:ℝ)/sqrt (P n).card)-
        sqrt (m n:ℝ)*(((P n).card:ℝ)-m n)/(D n*S n))≤sqrt (m n:ℝ)*rho (v n) (k n)/S n := by
  classical
  let T (n : ℕ) := ∑i∈P n,min (v n i) (M n)
  let N' (n : ℕ) := max (P n).card (N n)
  have room' (n) : (P n).card≤N' n := le_max_left _ _
  let e (n) := Fin.castLEEmb (room' n)
  have eq : ∀ᶠn in atTop,N' n=N n := fit.mono (fun n b=>max_eq_right b)
  have aspect' : Tendsto (fun n=>(N' n:ℝ)/(P n).card) atTop (𝓝 g) :=
    aspect.congr' (eq.mono fun n h=>by change (N n:ℝ)/(P n).card=(N' n:ℝ)/(P n).card; rw [h])
  obtain ⟨L,lp,safe⟩ := omission_probability_scales e room' grow gt aspect' up zero broad hp below bp del mp effective
  filter_upwards [safe,original,scales,up,mp,effective,eq] with n safe orig phys uPos mPos rank same
  obtain ⟨room,large,raw,entropy⟩ := safe
  obtain ⟨hm,np,popfit,omits,norm⟩ := orig
  obtain ⟨ap,cn,dp,more,sp,weak,weakmass,pop,noise,cap⟩ := phys
  have rp : 0<((P n).card:ℝ) := by exact_mod_cast lp.trans_le room
  have mass : 0<T n := by
    have : 0<T n/M n := (mul_pos bp rp).trans_le rank
    exact (div_pos_iff_of_pos_right mPos).mp this
  exact original_flat_omission_bound (k n) (m n) (N' n) L hm (by simpa only [same] using np) (v n) (vp n) norm (P n)
    room lp (room' n) (by simpa only [same] using popfit) omits (e n) ap cn dp more uPos hp mPos del ds sp weak weakmass
    (by simpa only [same] using pop) (by simpa only [same] using noise) cap mass large raw entropy

#print axioms original_flat_omission_sequence
end VolumePaper.MultiEnd
