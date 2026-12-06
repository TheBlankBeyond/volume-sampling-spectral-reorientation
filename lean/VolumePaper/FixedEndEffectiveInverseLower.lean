import VolumePaper.FixedEndEffectiveRanks
import VolumePaper.FixedEndEffectiveAspect
import VolumePaper.FixedEndInverseParameters
import VolumePaper.FixedEndInverseAspect
import VolumePaper.FixedEndInverseAssemble
import VolumePaper.FixedEndInverseRetained
import VolumePaper.FixedEndInversePhysicalLower
import VolumePaper.FixedEndInverseLowerCompare

namespace VolumePaper.FixedEnd
open Filter Finset Matrix VolumePaper.Model
open scoped Topology
noncomputable section

private theorem inverseBandRank_strict (l M : ℕ) : StrictMono (inverseBandRank l M) :=
  strictMono_nat_of_lt_succ (fun i => by
    change inverseBandRank l M i < inverseBandRank l M i+1+⌈(inverseTailCap l M (inverseBandRank l M i))⁻¹⌉₊
    omega)

private theorem inverseTailCap_after_band {l M i n : ℕ}
    (v : Fin n→ℝ) (vp : ∀ j,0≤v j)
    (a : 0 < inverseTailCap l M (inverseBandRank l M i))
    (h : ∀ j : Fin n,inverseBandRank l M (i+1) ≤ j.val →
       ((inverseBandRank l M (i+1)-(l-1):ℕ):ℝ)*v j≤1) :
    ∀ j : Fin n,inverseBandRank l M (i+1) ≤ j.val → v j ≤ inverseTailCap l M (inverseBandRank l M i) := by
  let r := inverseBandRank l M i
  let b := inverseBandRank l M (i+1)
  let A := inverseTailCap l M r
  have e : b=r+1+⌈A⁻¹⌉₊ := rfl
  have ri : l≤r := (inverseBandRank_strict l M).monotone (Nat.zero_le i)
  have u : ⌈A⁻¹⌉₊≤b-(l-1) := by omega
  have t : A⁻¹≤((b-(l-1):ℕ):ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast u)
  intro j hj
  have h' := h j hj
  have c := (mul_le_mul_of_nonneg_right t (vp j)).trans h'
  simpa only [mul_one] using (inv_mul_le_iff₀ a).mp c

/-- Uniform lower comparison with a bounded-rank inverse trial. The
only physical orientation is constructed using the original positive
inverse spectrum. -/
theorem effective_inverse_lower {l M n : ℕ} (hl : 0<l) (hm : 4*(l+1)≤M)
    (onset : effectiveInverseOnset l M≤n) :
    inverseInfimum l (Set.Iic (effectiveInverseCutoff l M))-6*(M:ℝ)⁻¹≤C n (n-l) := by
  have mpos : 0<M := by omega
  have cut_eq : inverseBandRank l M (inverseBandCount M+1)=effectiveInverseCutoff l M :=
    effective_inverse_ranks_eq hl mpos _
  rw [←cut_eq]
  let p := inverseBandRank l M
  let J := inverseBandCount M
  let R := p (J+1)
  let δ := inverseDust M
  let η := inverseNoise l M
  let μ : ℝ := (M:ℝ)⁻¹
  let f := η/8
  let H := inverseDepth l M
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have m4 : 4≤M := by omega
  have μp : 0<μ := inv_pos.mpr mp
  have μ1 : μ<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<M by omega))
  have jp : 0<J := by dsimp [J,inverseBandCount]; positivity
  have pr := inverseBandRank_strict l M
  have JL : l<R := by exact pr (by omega : 0<J+1)
  have smallBand : (J:ℝ)⁻¹=(2*(M:ℝ))⁻¹*(δ/2) := by
    dsimp only [J,inverseBandCount,δ,inverseDust]
    push_cast
    field_simp [mp.ne'] <;> norm_num
  have bandhalf : (J:ℝ)⁻¹≤1/2 := by
    have j2 : (2:ℝ)≤J := by
      have mm : 1≤M := by omega
      exact_mod_cast (show 2≤J by dsimp [J,inverseBandCount]; have := Nat.pow_le_pow_left mm 3; omega)
    rw [one_div]
    exact (inv_le_inv₀ (by exact_mod_cast jp : 0<(J:ℝ)) (by norm_num : 0<(2:ℝ))).mpr j2
  let N₀ (i : Fin (J+1)) := effectiveAspectSize l M (effectiveInverseRanks l M i.val) (effectiveInverseRanks l M (i.val+1))
  have all : effectiveInverseCutoff l M+1+∑ i,N₀ i≤n := onset
  have hn : R+1≤n := by rw [show R=effectiveInverseCutoff l M from cut_eq]; omega
  have dims (i : Fin (J+1)) :
    ∃ a h N A c : ℕ,
      H (p i.val)≤h ∧ h<2*(H (p i.val)) ∧ N=h*2^a ∧ N+A=n ∧ p (i.val+1)≤c ∧ c≤n ∧ p (i.val+1)<n ∧
      N=p i.val+(c-p (i.val+1)) ∧ A=(p (i.val+1)-p i.val)+(n-c) ∧ 0<N ∧ 0<A ∧ p i.val≤N ∧
      (2*(M:ℝ))⁻¹*(n:ℝ)≤A ∧
      1-2/(M:ℝ)≤(N:ℝ)/(n:ℝ) ∧ (N:ℝ)/(n:ℝ)≤1 ∧
      (p (i.val+1):ℝ)≤δ/2*((n-p (i.val+1):ℕ):ℝ) ∧
      (h:ℝ)/(((N-h:ℕ):ℝ)+1)≤η/4 := by
    let b := p (i.val+1)
    let r := p i.val
    let h := H r
    let t := 2*b*M^2+1
    let U := 8*h*effectiveNoiseDen l M+1
    have ⟨δp,ηp,_,_,_,hmH,_,_⟩ := inverse_cut_constants hl hm r
    have ss : N₀ i≤n := (Finset.single_le_sum (fun j _ => Nat.zero_le (N₀ j)) (Finset.mem_univ i)).trans (by omega)
    have heq : h=effectiveDepth l M r := effective_depth_eq l M r
    have rr : r=effectiveInverseRanks l M i.val := effective_inverse_ranks_eq hl mpos _
    have bb : b=effectiveInverseRanks l M (i.val+1) := effective_inverse_ranks_eq hl mpos _
    have nn : 4*(U+b+h+M*(b+1)+t+1)≤n := by
      simpa only [N₀,←rr,←bb,effectiveAspectSize,←heq,U,t] using ss
    have tp : 2*(b:ℝ)/δ<t := by
      dsimp only [δ,inverseDust,t]
      push_cast
      simp only [div_inv_eq_mul]
      linarith
    have uP : 2*(h:ℝ)/(η/4)<U := by
      dsimp only [η,U]
      rw [effective_noise_den_eq]
      push_cast
      simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
      linarith only [show 0<(1:ℝ) by norm_num,show 2*(h:ℝ)*(4*(effectiveNoiseDen l M:ℝ))=8*h*effectiveNoiseDen l M by ring]
    exact inverse_dyadic_aspect_at M h b r m4 hmH (pr (Nat.lt_succ_self _)).le δ (η/4) δp (by positivity) t U n tp uP nn
  have ln : l<n := by omega
  apply le_csInf
  · exact ⟨_,fun _ => 1,fun _ => zero_lt_one,rfl⟩
  rintro z ⟨v,vp,rfl⟩
  obtain ⟨w,wp,ord,normal,ratio⟩ := normalized_sorted_inverse hl ln.le v vp
  rw [←ratio]
  have wnorm : massAfter w (l-1)=1 := (mass_after_initial (by omega) w).trans normal
  obtain ⟨i,_,band,weights⟩ := affordable_inverse_band w (fun j => (wp j).le) ord jp p
    (by dsimp [p,inverseBandRank]; omega) pr (by omega : p (J+1)≤n) wnorm
  let r := p i.val
  let b := p (i.val+1)
  let A := inverseTailCap l M r
  have ri : r≤R := by
    change inverseBandRank l M i.val ≤ inverseBandRank l M (J+1)
    exact pr.monotone (by have := i.isLt; omega)
  let a (j : Fin r) := w ⟨j.val,by have := j.isLt; omega⟩
  let S := massAfter w b
  let s := S+δ
  have lr : l≤r := pr.monotone (Nat.zero_le _)
  have rp : 0<r := hl.trans_le lr
  have rb : r≤b := (pr (Nat.lt_succ_self _)).le
  have Bi : b≤R := pr.monotone (by have := i.isLt; omega)
  have ⟨δp,ηp,η1,fp,f1,hmH,bins,Ap,AA,hA,hCA,err,coeff⟩ := inverse_cut_constants hl hm r
  obtain ⟨a₀,h,N,R₀,c,lh,hh,size,sz,bc,cn,bn,Nc,Rc,Np,Rp,rN,rFrac,hFrac,protectFrac,capB,room⟩ := dims i
  have eBand : massAfter w r-massAfter w b≤(2*(M:ℝ))⁻¹*(δ/2) := smallBand ▸ band
  have uP : 0<(2*(M:ℝ))⁻¹ := by positivity
  obtain ⟨e,Llabel,reserve⟩ := inverse_reserve_diagonal_cap rb bc cn bn Nc Rc Rp w (fun j => (wp j).le)
    ord δ ((2*(M:ℝ))⁻¹) δp uP rFrac capB eBand (by
      rw [←wnorm]
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hp
        simp only [mem_filter,mem_univ,true_and] at hp ⊢
        exact (by omega : l-1≤b).trans hp
      · exact fun j _ _ => (wp j).le)
  have far := inverseTailCap_after_band w (fun j => (wp j).le) Ap weights
  have SP : 0≤S := sum_nonneg (fun j _ => (wp j).le)
  have S1 : S≤1 := by
    rw [←wnorm]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hp
      simp only [mem_filter,mem_univ,true_and] at hp ⊢
      exact (by omega : l-1≤b).trans hp
    · exact fun j _ _ => (wp j).le
  have ss : δ≤s := by dsimp only [s]; linarith only [SP]
  have sp := δp.trans_le ss
  have sa : 0<2^a₀ := pow_pos (by decide) _
  let d := 2^a₀-1
  have dy : d+1=2^a₀ := by dsimp [d]; omega
  have eq : d*h=N-h := by rw [size,←dy,Nat.mul_add,mul_one,mul_comm d h]; omega
  have room₀ : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))≤η/4 := by
    rw [eq,←mul_div_assoc]
    calc
      _ ≤ (h:ℝ)/(((N-h:ℕ):ℝ)+1) :=
        div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left S1 (Nat.cast_nonneg h)) (by positivity)
      _ ≤ _ := room
  have h1 : (h:ℝ)*A≤η/8 := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh.le : (h:ℝ)≤2*(H r:ℝ)) Ap.le).trans hA
  have h2 : (h:ℝ)*(⌈(30/f)^4⌉₊:ℝ)*A≤η/8 := by
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh.le : (h:ℝ)≤2*(H r:ℝ)) (Nat.cast_nonneg _)) Ap.le).trans hCA
  have h3 : f*(S+(h:ℝ)*A)≤η/4 := by
    have q : S+(h:ℝ)*A≤2 := by linarith only [h1,S1,η1]
    have t : f*(S+(h:ℝ)*A)≤(η/8)*2 := mul_le_mul_of_nonneg_left q fp.le
    linarith only [t]
  have ⟨err₁,err₂⟩ := err h lh s ss
  have err₁' : (((r+1).choose 2+1:ℕ):ℝ)/h*((r:ℝ)/s)≤μ := by
    rw [show (((r+1).choose 2+1:ℕ):ℝ)/h*((r:ℝ)/s)=
       (((r+1).choose 2+1:ℕ):ℝ)*(r:ℝ)/(h*s) by rw [div_mul_div_comm]]
    exact err₁
  have dimR : r≤h := by
    have one : r≤(r+1).choose 2+1 := by
      cases r with
      | zero => simp
      | succ r => rw [show r.succ+1=r+2 by omega,Nat.choose_succ_succ]; simp <;> omega
    exact one.trans (bins.trans_le lh).le
  have physical := inverse_real_active_comparison hl ln.le rp dimR rN rb bn.le Np Rp sz
    (size.trans (congrArg (fun z => h*z) dy.symm)) dy (bins.trans_le lh) e Llabel w wp ord
    s S η f A μ SP sp ηp.le fp f1 Ap.le μp le_rfl far
    (by linarith only [room₀,ηp])
    (by dsimp only [s]; linarith only [room₀,h1,δp,ηp])
    (by linarith only [room₀,h2,h3,ηp])
    reserve err₁' err₂
  have mn := inverse_original_coefficient_compare hl (by omega : l-1≤r) rb bn w wp ord wnorm
    δ A (1/2) μ δp Ap.le (by norm_num)
    (by linarith only [band,bandhalf]) far (coeff S SP S1) μ1
  have b0 : 0≤(N:ℝ)/(n:ℝ) := by positivity
  have xR := inverse_physical_ratio_from_trial hl ln.le w wp a (fun _ => wp _) s sp
    ((N:ℝ)/(n:ℝ)) (3*μ) μ b0 (by positivity) μp.le μ1
    (normalized_inverse_coefficient_cap hl ln.le w wp ord wnorm) mn physical
  have lt := inverse_trial_error hl (Set.Iic R) (show r∈Set.Iic R from (rb.trans Bi))
    a (fun _ => wp _) s sp ((N:ℝ)/(n:ℝ)) μ (3*μ) b0 protectFrac μp.le (by positivity)
  have p : 2/(M:ℝ)=2*μ := by dsimp only [μ]; ring
  rw [p] at hFrac
  exact (show _≤_ from by linarith only [hFrac]).trans (lt.trans xR)


end
end VolumePaper.FixedEnd

