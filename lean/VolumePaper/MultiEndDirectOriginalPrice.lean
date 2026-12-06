import VolumePaper.MultiEndDirectDealScore
import VolumePaper.MultiEndDirectOriginalCut
import VolumePaper.MultiEndDirectRatioGeometry

namespace VolumePaper.MultiEnd
open Real Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

def directUniformNoise (C M : ℝ) (J : ℕ) := M+2*((J:ℝ)+1)*C

/-- Original-game price with every choice of orientation and fine
allocation eliminated. Only the uniform truncation and rank debits remain. -/
theorem direct_original_price {k m r h N J q k₀ : ℕ} (v : Fin (k+m)→ℝ) (w : Fin m→ℝ)
    (vp : ∀i,0<v i) {A C M ε F η g u H δ τ : ℝ}
    (cut : DirectOriginalCut r v w C M ε) (ap : 0≤A) (cp : 0<C) (mp : 0<M)
    (hard : x v k≤2*A*sqrt (k:ℝ)) (kp : 0<k) (side : k≤m)
    (gt : 1<g) (rn : r≤N) (kn : k≤N) (bp : 0<N-r)
    (hp : 1≤h) (hj : h≤J) (fit : h*N-r≤m)
    (extra : min (((m-(h*N-r):ℕ):ℝ)*(C/k)) (((h*N:ℕ):ℝ)*extendedTail w (h*N-r))≤η+(J:ℝ)*C/k)
    (prem : F≤1+(r:ℝ)/m) (qp : 0<q) (qk : q≤k)
    (rbuf : (q:ℝ)≤2*r-k-2*x v k/omissionRoot k)
    (lp : 0<omissionRoot k) (up : 0<u) (hn : 0≤H) (dp : 0<δ) (ds : δ<1) (tp : 0<τ)
    (counts : 4*h≤2^k₀) (k₀p : 0<k₀)
    (budget : (omissionRoot k/2)⁻¹*(directUniformNoise C M J/k)≤(u/N)/2)
    (ready : DirectMenuReady N r q k₀ u (directUniformNoise C M J/k) H δ τ)
    (rates : (N:ℝ)/(N-r:ℕ)+(N:ℝ)/q≤directRatioCap g ∧ (N:ℝ)/q≤g+1 ∧
      (N:ℝ)/(N-r:ℕ)≤g/(g-1)+1) :
    let T := ∑i,w i
    let E := 2*((J:ℝ)*C/k)+(g+1)*((k-q:ℕ):ℝ)*(J:ℝ)^2*(C/k)
    (1-δ)*H*(F*T-(η+E)-τ*directRatioCap g)-(g/(g-1)+1)*M-
      ((k:ℝ)-r)*omissionRoot k≤x v k := by
  let b := N-r
  let d := h-1
  let y := m-(h*N-r)
  let c := C/(k:ℝ)
  let big := directUniformNoise C M J/(k:ℝ)
  have wid : d+1=h := by dsimp [d];omega
  have row : r+b=N := by dsimp [b];omega
  have idx : b+N*d=h*N-r := by rw [←wid,Nat.add_mul,one_mul,Nat.mul_comm d N];dsimp [b];omega
  have sz : b+(N*d+y)=m := by dsimp [y];omega
  have room : k≤r+m := by omega
  have mk := kp.trans_le side
  have np := kp.trans_le kn
  obtain ⟨z,zp,head,tail,subgame⟩ := original_direct_head_subgame cut.rank room v vp
  obtain ⟨deal⟩ := original_direct_spectral_deal np mk row sz z w cut.positive cut.order cut.cap
    (fun j=>by rw [tail];exact cut.phys j)
  let T := ∑i,w i
  let B := ∑i,deal.wB i
  let S := ∑i,∑j,deal.wD i j
  have c0 : 0<c := div_pos cp (Nat.cast_pos.mpr kp)
  have T0 : 0≤T := sum_nonneg fun i _=>(cut.positive i).le
  have B0 : 0≤B := sum_nonneg fun i _=>(deal.bpos i).le
  have S0 : 0≤S := sum_nonneg fun i _=>sum_nonneg fun j _=>(deal.dpos i j).le
  have W0 : 0≤∑a,∑i,deal.wC a i := sum_nonneg fun a _=>sum_nonneg fun i _=>(deal.cpos a i).le
  have Tcap : T≤M := (sum_le_sum fun i _=>cut.phys i).trans cut.bound
  have eqmass : B+(∑a,∑i,deal.wC a i)+S=T := deal.mass
  have Scap : S≤M := by linarith only [eqmass,Tcap,B0,W0]
  have Bcap : B≤M := by linarith only [eqmass,Tcap,S0,W0]
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have jr : (h:ℝ)≤J := by exact_mod_cast hj
  have jn := Nat.cast_nonneg (α:=ℝ) J
  have cfit : c≤big := by
    apply div_le_div_of_nonneg_right _ kr.le
    dsimp only [directUniformNoise];nlinarith only [mp.le,cp.le,mul_nonneg jn cp.le]
  have guard : ((d+1:ℕ):ℝ)*c+(S/N+((d+1:ℕ):ℝ)*extendedTail w (b+N*d))≤big := by
    have s := (div_le_div_of_nonneg_right Scap (Nat.cast_nonneg N)).trans
      (div_le_div_of_nonneg_left mp.le kr (Nat.cast_le.mpr kn))
    have t := mul_le_mul_of_nonneg_left deal.overflow_cap (Nat.cast_nonneg (α:=ℝ) (d+1))
    rw [wid] at t ⊢
    have bound := mul_le_mul_of_nonneg_right jr c0.le
    have extra' : (J:ℝ)*c+(M/k+(J:ℝ)*c)≤big := by
      dsimp [c,big,directUniformNoise];field_simp;nlinarith only [cp.le]
    linarith only [t,s,bound,extra']
  have score := direct_deal_score deal zp room np bp qp
    (rbuf.trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left subgame (by norm_num : (0:ℝ)≤2)) lp.le) _))
    (fun i=>by rw [head];exact cut.floor _ i.isLt)
    lp up c0.le (c0.trans_le cfit) cfit budget guard (by simpa only [wid] using counts)
    k₀p dp ds tp ready
  let per := min S ((N:ℝ)*(h:ℝ)*extendedTail w (h*N-r))
  have loss : per≤η+(J:ℝ)*C/k := by
    have fy : S≤(y:ℝ)*c := deal.fine_mass
    apply le_trans _ extra
    apply min_le_min fy
    rw [Nat.cast_mul,mul_comm (h:ℝ)]
  have prem' : (F-1)*T≤((N:ℝ)/b-1)*B :=
    (mul_le_mul_of_nonneg_right (by linarith only [prem] : F-1≤(r:ℝ)/m) T0).trans
      (direct_bridge_premium (Nat.cast_pos.mpr bp) (Nat.cast_pos.mpr mk)
        (Nat.cast_nonneg _) (by exact_mod_cast row) deal.bridge_mass)
  have debit : (N:ℝ)/b*B≤(g/(g-1)+1)*M := mul_le_mul rates.2.2 Bcap B0
    (by have den := sub_pos.mpr gt;have pos := zero_lt_one.trans gt; positivity)
  have dJ : (d:ℝ)≤J := Nat.cast_le.mpr (by dsimp [d];omega)
  have qloss : 0≤(k:ℝ)-q := sub_nonneg.mpr (Nat.cast_le.mpr qk)
  have rev := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right rates.2.1 qloss)
      (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) h) jr 2) (sq_nonneg _) (by positivity)) c0.le
  have err : (d:ℝ)*c+per+(N:ℝ)/q*((k:ℝ)-q)*(h:ℝ)^2*c≤
      η+(2*((J:ℝ)*C/k)+(g+1)*((k-q:ℕ):ℝ)*(J:ℝ)^2*c) := by
    rw [Nat.cast_sub qk,mul_div_assoc]
    linarith only [loss,rev,mul_le_mul_of_nonneg_right dJ c0.le,show (J:ℝ)*C/k=(J:ℝ)*c by ring]
  have coeff := mul_le_mul_of_nonneg_left rates.1 tp.le
  have lower : F*T-(η+(2*((J:ℝ)*C/k)+(g+1)*((k-q:ℕ):ℝ)*(J:ℝ)^2*c))-τ*directRatioCap g≤
      T+((N:ℝ)/b-1)*B-((d:ℝ)*c+per+(N:ℝ)/q*((k:ℝ)-q)*(h:ℝ)^2*c)-τ*((N:ℝ)/b+(N:ℝ)/q) := by
    linarith only [prem',err,coeff]
  dsimp only at score
  have widR : ((d+1:ℕ):ℝ)=(h:ℝ) := congrArg (fun n : ℕ=>(n:ℝ)) wid
  rw [widR,idx] at score
  have both := sub_le_sub (mul_le_mul_of_nonneg_left lower (mul_nonneg (sub_nonneg.mpr ds.le) hn)) debit
  exact (sub_le_sub_right both (((k:ℝ)-r)*omissionRoot k)).trans (score.trans subgame)

#print axioms direct_original_price
end
end VolumePaper.MultiEnd
