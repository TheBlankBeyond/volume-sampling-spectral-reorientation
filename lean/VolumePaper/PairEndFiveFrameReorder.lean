import VolumePaper.PairEndFiveFrameExterior
import VolumePaper.PairEndPlanarFrameChart

namespace VolumePaper.PairEnd.FiveFrameReorder
open Matrix Finset VolumePaper.Model VolumePlanar FiveFrameLocal
open scoped BigOperators Classical
noncomputable section

/-- A relabeling can put any two different labels first, in the prescribed
order. The construction preserves all other rows as a finite bijection. -/
private theorem put_first_two {n : ℕ} {l r i j : Fin n} (lr : l≠r) (ij : i≠j) :
    ∃ e : Equiv.Perm (Fin n),e l=i ∧ e r=j := by
  let p := Equiv.swap l i
  let t := p.symm j
  have pl : p l=i := Equiv.swap_apply_left l i
  have tl : t≠l := by
    intro e
    have eq := congrArg p e
    rw [Equiv.apply_symm_apply,pl] at eq
    exact ij eq.symm
  refine ⟨(Equiv.swap r t).trans p,?_,?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne lr tl.symm,pl]
  · simp only [Equiv.trans_apply,Equiv.swap_apply_left,t,Equiv.apply_symm_apply]

/-- One global reflection suffices to place at least two of three given
real coordinates in the nonnegative half-line. Their order respects the
secondary key used by the compact chart. -/
private theorem three_signed_pair (p y : Fin 3→ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ η : ℝ,
      η^2=1 ∧ 0≤η*y (σ 0) ∧ 0≤η*y (σ 1) ∧ p (σ 1)≤p (σ 0) := by
  let c (i : Fin 3) : Bool := decide (0≤y i)
  have no : ¬ Function.Injective c := by
    intro h
    have bad := Fintype.card_le_of_injective c h
    simp at bad
  unfold Function.Injective at no
  push Not at no
  obtain ⟨l,r,same,ne⟩ := no
  have H : ∃ η : ℝ,η^2=1 ∧ 0≤η*y l ∧ 0≤η*y r := by
    by_cases pos : 0≤y l
    · have pr : 0≤y r := by
        rw [show c l=true from decide_eq_true pos] at same
        exact of_decide_eq_true same.symm
      exact ⟨1,by norm_num,by simpa using pos,by simpa using pr⟩
    · have pr : ¬0≤y r := by
        intro h
        have b : c l=false := decide_eq_false pos
        have a : c r=true := decide_eq_true h
        rw [a,b] at same
        contradiction
      exact ⟨-1,by norm_num,by simpa using (lt_of_not_ge pos).le,
        by simpa using (lt_of_not_ge pr).le⟩
  obtain ⟨η,hs,hl,hr⟩ := H
  rcases le_total (p r) (p l) with q|q
  · obtain ⟨e,e0,e1⟩ := put_first_two (l:=(0:Fin 3)) (r:=1) (by decide) ne
    exact ⟨e,η,hs,e0.symm ▸ hl,e1.symm ▸ hr,by simpa only [e0,e1] using q⟩
  · obtain ⟨e,e0,e1⟩ := put_first_two (l:=(0:Fin 3)) (r:=1) (by decide) ne.symm
    exact ⟨e,η,hs,e0.symm ▸ hr,e1.symm ▸ hl,by simpa only [e0,e1] using q⟩

private theorem sign_fix_first (u : ℝ) : ∃ s : ℝ,s^2=1 ∧ s*u=|u| := by
  rcases le_total 0 u with h|h
  · exact ⟨1,by norm_num,by simpa only [one_mul,abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by simpa only [neg_one_mul,abs_of_nonpos h]⟩

def rowGramWeight (V : Fin 5→ℝ×ℝ) (i j : Fin 5) :=
  ((V i).1*(V j).2-(V i).2*(V j).1)^2

theorem chart_weight_invariant (V : Fin 5→ℝ×ℝ) (e : Equiv.Perm (Fin 5))
    (η : ℝ) (hs : η^2=1) (s : Fin 5→ℝ) (sp : ∀ i,(s i)^2=1)
    (z : Fin 5→ℝ×ℝ)
    (H : ∀i,z i=(s i*(V (e i)).1,s i*η*(V (e i)).2)) :
    ∀i j,rowGramWeight z i j=rowGramWeight V (e i) (e j) := by
  intro i j
  unfold rowGramWeight
  rw [H i,H j]
  simp only [Prod.fst,Prod.snd]
  rw [show s i*(V (e i)).1*(s j*η*(V (e j)).2)-
      s i*η*(V (e i)).2*(s j*(V (e j)).1)=
      s i*s j*η*((V (e i)).1*(V (e j)).2-(V (e i)).2*(V (e j)).1) by ring,
    mul_pow,mul_pow,mul_pow,sp,sp,hs]
  ring

theorem chart_denominator_sum (x : Fin 6→ℝ) (e : Fin 10) :
    denominator x e=
      (∑j,rowGramWeight (chartRows x) (edges e).1 j)+
      (∑j,rowGramWeight (chartRows x) (edges e).2 j) := by
  rw [denominator_chart]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  fin_cases e <;> simp [denForm,chartWeights,chartRows,edges,rowGramWeight] <;> ring

/-- Transport a complete chart certificate back to an arbitrary real
five-row Parseval frame. The certificate sees all five physical rows. -/
theorem five_frame_upper_of_chart (τ : ℝ) (tp : 0<τ)
    (chart : ∀ x : Fin 6→ℝ,FiveFrameExterior.inside FiveFrameExterior.outer x →
      x 2≤x 0 → (∀e,w x e≤1) → ∃e,0<w x e ∧ τ*denominator x e≤w x e)
    (U : RMat 5 2) (UP : Parseval U) :
    basisCost U≤τ⁻¹ := by
  obtain ⟨T,i,j,tn,ij,i0,i1,j0,j1,cap,coordinates⟩ := maximal_minor_chart U UP
  obtain ⟨p,p0,p1⟩ := put_first_two (l:=(0:Fin 5)) (r:=1) (by decide) ij
  let V : Fin 5→ℝ×ℝ := fun k => ((U*T) k 0,(U*T) k 1)
  let tail (k : Fin 3) := p (k.natAdd 2)
  have chose (k : Fin 3) := sign_fix_first (V (tail k)).1
  choose s hs sh using chose
  let b (k : Fin 3) := |(V (tail k)).1|
  let c (k : Fin 3) := s k*(V (tail k)).2
  obtain ⟨σ,η,ηs,c0,c1,order⟩ := three_signed_pair b c
  let lift : Equiv.Perm (Fin 5) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 2)) σ).trans (@finSumFinEquiv 2 3))
  let E := lift.trans p
  have E0 : E 0=i := by
    change E ((0:Fin 2).castAdd 3)=i
    simpa [E,lift,finSumFinEquiv_symm_apply_castAdd] using p0
  have E1 : E 1=j := by
    change E ((1:Fin 2).castAdd 3)=j
    simpa [E,lift,finSumFinEquiv_symm_apply_castAdd] using p1
  have Er (k : Fin 3) : E (k.natAdd 2)=tail (σ k) := by
    change p ((@finSumFinEquiv 2 3) ((Equiv.sumCongr (Equiv.refl (Fin 2)) σ)
      ((@finSumFinEquiv 2 3).symm (k.natAdd 2))))=p ((σ k).natAdd 2)
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  let x : Fin 6→ℝ := ![b (σ 0),η*c (σ 0),b (σ 1),η*c (σ 1),b (σ 2),η*c (σ 2)]
  let t : Fin 5→ℝ := ![1,η,s (σ 0),s (σ 1),s (σ 2)]
  have ts (a : Fin 5) : (t a)^2=1 := by
    fin_cases a <;> first | exact ηs | exact hs _ | simp [t]
  have xyz (a : Fin 5) : chartRows x a=(t a*(V (E a)).1,t a*η*(V (E a)).2) := by
    fin_cases a
    · change (1,0)=(t 0*(V (E 0)).1,t 0*η*(V (E 0)).2)
      simp [E0,V,i0,i1,t]
    · change (0,1)=(t 1*(V (E 1)).1,t 1*η*(V (E 1)).2)
      simp [E1,V,j0,j1,t,←pow_two,ηs]
    · change (b (σ 0),η*c (σ 0))=(s (σ 0)*(V (E ((0:Fin 3).natAdd 2))).1,
        s (σ 0)*η*(V (E ((0:Fin 3).natAdd 2))).2)
      rw [Er,sh]
      dsimp [b,c]; congr 1; ring
    · change (b (σ 1),η*c (σ 1))=(s (σ 1)*(V (E ((1:Fin 3).natAdd 2))).1,
        s (σ 1)*η*(V (E ((1:Fin 3).natAdd 2))).2)
      rw [Er,sh]
      dsimp [b,c]; congr 1; ring
    · change (b (σ 2),η*c (σ 2))=(s (σ 2)*(V (E ((2:Fin 3).natAdd 2))).1,
        s (σ 2)*η*(V (E ((2:Fin 3).natAdd 2))).2)
      rw [Er,sh]
      dsimp [b,c]; congr 1; ring
  have cap' (a d : Fin 5) : rowGramWeight V a d≤1 := cap a d
  have h := chart_weight_invariant V E η ηs t ts (chartRows x) xyz
  have capx (e : Fin 10) : w x e≤1 := by
    change rowGramWeight (chartRows x) (edges e).1 (edges e).2≤1
    rw [h]; exact cap' _ _
  have η1 : |η|=1 := by
    have eq := congrArg Real.sqrt ηs
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_one] using eq
  have babs (k : Fin 3) : |b k|≤1 := by
    rw [show b k=|(U*T) (tail k) 0| from rfl,abs_abs]
    exact coordinates _ _
  have cabs (k : Fin 3) : |η*c k|≤1 := by
    have sg : |s k|=1 := by
      have eq := congrArg Real.sqrt (hs k)
      simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_one] using eq
    change |η*(s k*(U*T) (tail k) 1)|≤1
    rw [abs_mul,abs_mul,η1,sg,one_mul,one_mul]
    exact coordinates _ _
  have shape : FiveFrameExterior.inside FiveFrameExterior.outer x := by
    have sc : 0<(FiveFrameExterior.scale:ℝ) := by norm_num [FiveFrameExterior.scale]
    have hpos (k : Fin 3) : 0≤b k := abs_nonneg _
    have L (u : ℝ) (f : 0≤u) (g : |u|≤1) :
        FiveFrameExterior.encloses ⟨0,FiveFrameExterior.scale⟩ ((FiveFrameExterior.scale:ℝ)*u) := by
      exact ⟨by simpa using mul_nonneg sc.le f,by simpa using mul_le_mul_of_nonneg_left (abs_le.mp g).2 sc.le⟩
    intro k
    fin_cases k
    · exact L _ (hpos _) (babs _)
    · exact L _ c0 (cabs _)
    · exact L _ (hpos _) (babs _)
    · exact L _ c1 (cabs _)
    · exact L _ (hpos _) (babs _)
    · change FiveFrameExterior.encloses ⟨-FiveFrameExterior.scale,FiveFrameExterior.scale⟩
        ((FiveFrameExterior.scale:ℝ)*(η*c (σ 2)))
      exact ⟨by simpa using mul_le_mul_of_nonneg_left (abs_le.mp (cabs (σ 2))).1 sc.le,
        by simpa using mul_le_mul_of_nonneg_left (abs_le.mp (cabs (σ 2))).2 sc.le⟩
  obtain ⟨f,wp,dx⟩ := chart x shape order capx
  let a := (edges f).1
  let d := (edges f).2
  have ad : a≠d := by
    intro eq
    have pose : 0<rowGramWeight (chartRows x) a d := wp
    simp [eq,rowGramWeight,mul_comm] at pose
  have diag : denominator x f=(∑q,rowGramWeight V (E a) q)+(∑q,rowGramWeight V (E d) q) := by
    rw [chart_denominator_sum]
    change (∑q,rowGramWeight (chartRows x) a q)+(∑q,rowGramWeight (chartRows x) d q)=_
    simp only [h,E.sum_comp]
  rw [diag] at dx
  have pos : 0<rowGramWeight V (E a) (E d) := (h a d) ▸ wp
  have non (v w : Fin 5) : 0≤rowGramWeight V v w := sq_nonneg _
  have rp : 0<(∑q,rowGramWeight V (E a) q)+(∑q,rowGramWeight V (E d) q) :=
    add_pos_of_pos_of_nonneg (pos.trans_le (single_le_sum (fun q _ => non _ q) (mem_univ (E d))))
      (sum_nonneg (fun q _ => non _ q))
  have wf : w x f=rowGramWeight V (E a) (E d) := h a d
  rw [wf] at dx
  exact planar_frame_chart_upper U UP T tn τ tp (fun eq => ad (E.injective eq)) rp dx

#print axioms chart_denominator_sum
#print axioms five_frame_upper_of_chart
end
end VolumePaper.PairEnd.FiveFrameReorder
