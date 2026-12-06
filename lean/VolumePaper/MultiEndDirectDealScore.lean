import VolumePaper.MultiEndDirectFlattenedGame
import VolumePaper.MultiEndOriginalDirectDeal
import VolumePaper.MultiEndDirectAddressFrame
import VolumePaper.MultiEndDirectFiniteErrors

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Same-frame transfer to the actual maximin on the allocated original
spectrum. S is the local tail, B is the bridge tail and L is the full head floor. -/
theorem direct_deal_score {r b N d m y k q₀ k₀ : ℕ}
    {v : Fin (r+m)→ℝ} {w : Fin m→ℝ} {c big L u H δ τ : ℝ}
    (deal : DirectSpectralDeal r b N d m y v w c) (vp : ∀i,0<v i)
    (kn : k≤r+m) (np : 0<N) (bp : 0<b) (qpos : 0<q₀)
    (room : (q₀:ℝ)≤2*r-k-2*x v k/L) (hl : ∀i : Fin r,L≤v (i.castAdd m))
    (lp : 0<L) (up : 0<u) (cp : 0≤c) (bigp : 0<big) (cfit : c≤big)
    (budget : (L/2)⁻¹*big≤(u/N)/2)
    (Kfit : ((d+1:ℕ):ℝ)*c+((∑i,∑j,deal.wD i j)/N+((d+1:ℕ):ℝ)*extendedTail w (b+N*d))≤big)
    (counts : 4*(d+1)≤2^k₀) (k₀p : 0<k₀) (dp : 0<δ) (ds : δ<1) (tp : 0<τ)
    (ready : DirectMenuReady N r q₀ k₀ u big H δ τ) :
    let h := ((d+1:ℕ):ℝ)
    let T := ∑i,w i
    let B := ∑i,deal.wB i
    let S := ∑i,∑j,deal.wD i j
    let η := min S ((N:ℝ)*h*extendedTail w (b+N*d))
    let E := d*c+η+(N:ℝ)/q₀*((k:ℝ)-q₀)*h^2*c
    (1-δ)*H*(T+((N:ℝ)/b-1)*B-E-τ*((N:ℝ)/b+(N:ℝ)/q₀))-
      ((N:ℝ)/b)*B-((k:ℝ)-r)*L≤x v k := by
  classical
  let h := ((d+1:ℕ):ℝ)
  let T := ∑i,w i
  let B := ∑i,deal.wB i
  let S := ∑i,∑j,deal.wD i j
  let A := S/N+h*extendedTail w (b+N*d)
  let η := min S ((N:ℝ)*h*extendedTail w (b+N*d))
  let E := d*c+η+(N:ℝ)/q₀*((k:ℝ)-q₀)*h^2*c
  let a := directLocalVar finProdFinEquiv deal.pile deal.wD
  let e := (pileAxes deal.pile).symm.trans deal.f
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have qr : 0<(q₀:ℝ) := by exact_mod_cast qpos
  have half : 0<L/2 := by positivity
  have ldim : (((d+1)*N:ℕ):ℝ)=(N:ℝ)*h := by simp [h,mul_comm]
  have alow (g j) : S-η≤N*a g j := by
    have z := deal.local_lower (finProdFinEquiv (j,g))
    rw [ldim] at z
    simpa only [η,S,a,directLocalVar,←mul_assoc] using z
  have acap (g j) : a g j≤A := by
    have z := deal.local_upper (finProdFinEquiv (j,g))
    rw [ldim] at z
    change _≤S/N+h*extendedTail w (b+N*d)
    calc
      a g j ≤ (S+h*extendedTail w (b+N*d)*N)/N := (le_div_iff₀ nr).mpr (by
        dsimp only [a,directLocalVar];change _≤(∑i,∑j,deal.wD i j)+_;dsimp only [h] at z ⊢;linarith only [z])
      _ = _ := by field_simp
  obtain ⟨F,D,mass,game⟩ := direct_flattened_game np kn deal.axes finProdFinEquiv deal.pile e deal.f deal.z
    v vp deal.wB (fun i=>(deal.bpos i).le) deal.wC (fun i j=>(deal.cpos i j).le) deal.wD deal.dpos
    half up cp deal.bcap deal.ccap ((mul_le_mul_of_nonneg_left cfit (inv_pos.mpr half).le).trans budget)
    ((mul_le_mul_of_nonneg_left Kfit (inv_pos.mpr half).le).trans budget) deal.spread deal.spread' alow acap
    (fun i=>by rw [deal.head];linarith only [hl i]) deal.bridge deal.contrast deal.fine
  obtain ⟨M,mo,ns,bs⟩ := direct_address_frame np deal.axes counts k₀p F a
    (fun i : DirectRoom (d+1) N q₀=>D i.val) deal.wB (fun i=>(deal.bpos i).le)
    (fun i=>(deal.bcap i).trans cfit) Kfit up bigp dp ds tp ready
  obtain ⟨p,dis,nobs,dim,score⟩ := game M mo
  have size : p.E.card+p.J.card≤k := by omega
  have debit : (r:ℝ)-p.E.card-p.J.card≤x v k/L := (le_div_iff₀ lp).mpr (by linarith only [dim])
  have ob : 2*(p.E.card:ℝ)+p.J.card≤k := by exact_mod_cast nobs
  have cut : q₀≤p.J.card := by
    have rr : (q₀:ℝ)≤p.J.card := by linarith only [debit,ob,room,show 2*x v k/L=2*(x v k/L) by ring]
    exact_mod_cast rr
  have gcut : q₀≤(p.E∪p.J).card := by rw [card_union_of_disjoint dis];omega
  have x₁ := mul_le_mul_of_nonneg_left (ns ⟨p,cut⟩) nr.le
  have x₂ := mul_le_mul_of_nonneg_left (bs ⟨p.E∪p.J,gcut⟩) nr.le
  have qp : 0<(p.J.card:ℝ) := qr.trans_le (Nat.cast_le.mpr cut)
  have ec : (p.E.card:ℝ)≤(k:ℝ)-q₀ := by exact_mod_cast (show (p.E.card:ℤ)≤k-q₀ by omega)
  let W := ∑i,(D p).w i
  have noise : T-B-E≤(N:ℝ)/p.J.card*W := by
    have seen := mass p
    change (p.J.card:ℝ)*((∑i,∑j,deal.wC i j)+S-d*c-η)-(N:ℝ)*(p.E.card*(d+1):ℕ)*(h*c)≤N*W at seen
    rw [Nat.cast_mul] at seen
    exact direct_deal_error nr.le qr (Nat.cast_le.mpr cut) (Nat.cast_nonneg _) ec cp deal.mass seen
  have hn : 0≤H := by obtain ⟨_,_,_,_,_,hn,_⟩ := ready;exact zero_le_one.trans hn
  apply direct_two_score_assembly nr br qr (Nat.cast_le.mpr cut) hn (sub_nonneg.mpr ds.le)
    (sub_le_self _ dp.le) tp.le (sum_nonneg (fun i _=>(deal.bpos i).le)) noise
  let q := (p.J.card:ℝ)
  have c1 : (N:ℝ)*((1-δ)*((W-τ)/q)*H) ≤
      (N:ℝ)*weightedGram (D p).w (directRowResolvent N u (((M.submatrix id (fun j=>deal.axes (.inl j))).submatrix p.rowMap id)ᵀ*(D p).O.val)) := by
    convert x₁ using 1 <;> ring
  let R := (M.submatrix id (fun j=>deal.axes (.inl j))).submatrix (directSetMap (p.E∪p.J)) id
  let Z := (M.submatrix id (fun j=>deal.axes (.inr j))).submatrix (directSetMap (p.E∪p.J)) id
  let G := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (p.E∪p.J).card))⁻¹
  have c2 : (N:ℝ)*((1-δ)*((B-τ)/b)*(H-1)) ≤ (N:ℝ)*weightedGram deal.wB (Zᵀ*G*Z) := by
    convert x₂ using 1 <;> ring
  have count' : (p.E.card:ℝ)+p.J.card≤k := by exact_mod_cast size
  have adjust := mul_le_mul_of_nonneg_right count' lp.le
  let U := M.submatrix id (fun j=>deal.axes (.inl j))
  let ng := weightedGram (D p).w (directRowResolvent N u ((U.submatrix p.rowMap id)ᵀ*(D p).O.val))
  let bg := weightedGram deal.wB (Zᵀ*G*Z)
  change _≤(N:ℝ)*ng at c1
  change _≤(N:ℝ)*bg at c2
  apply le_trans _ (show (N:ℝ)*bg+N*ng+2*(L/2)*((r:ℝ)-p.E.card-p.J.card)≤x v k from score)
  change (N:ℝ)*((1-δ)*((B-τ)/b)*(H-1))+N*((1-δ)*((W-τ)/q)*H)-((k:ℝ)-r)*L≤_
  linarith only [c1,c2,adjust]

#print axioms direct_deal_score
end
end VolumePaper.MultiEnd





