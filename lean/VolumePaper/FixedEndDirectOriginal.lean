import VolumePaper.FixedEndDirectLimit
import VolumePaper.FixedEndInverseFlatPhysical
import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.FixedEnd
open Filter Finset Matrix VolumePaper.Model
open scoped Topology
noncomputable section

theorem physical_rho_scale {n k : ℕ} (hk : k≤n) (a : Fin n→ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (spos : 0<s) : rho (fun j => s*a j) k=rho a k := by
  have eq : y (fun j => s*a j) k=s*y a k := by
    simp only [y,universal_elementary_scale,pow_succ]
    field_simp [spos.ne',(universal_elementary_positive hk a ha).ne']
  rw [rho,physical_maximin_scale hk a ha s spos,eq,mul_div_mul_left _ _ spos.ne']
  rfl

theorem physical_flat_rho {n k : ℕ} (hk : k<n) (s : ℝ) (hs : 0<s) :
    rho (fun _ : Fin n => s) k=1 := by
  let a : Fin n→ℝ := fun _ => 1
  have coeff (j : ℕ) : elementary a j=(n.choose j:ℝ) := by
    simp [elementary,a,Finset.card_powersetCard]
  have recu : (↑k+1:ℝ)*(n.choose (k+1):ℝ)=(n-k:ℕ)*(n.choose k:ℝ) := by
    have eq : (k+1)*n.choose (k+1)=(n-k)*n.choose k := by
      simpa [mul_comm] using Nat.choose_succ_right_eq n k
    exact_mod_cast eq
  have mean : y a k=(n-k:ℕ) := by
    rw [y,coeff,coeff,recu,mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.choose_pos hk.le).ne')]
  have upper := VolumePaper.Diffuse.x_le_volume_mean hk a (fun _ => one_pos)
  have lower : (n-k:ℕ)≤x a k := by
    apply x_lower_of_orientation hk.le a (fun _ => one_pos) 1 (by simp [Orthogonal,Parseval])
    intro I hI
    rw [physical_diagonal_residual a (fun _ => one_pos)]
    simp [a,card_compl,hI]
  have X : x a k=y a k := le_antisymm upper (mean.symm ▸ lower)
  have Y : y a k ≠ 0 := by rw [mean]; exact_mod_cast (Nat.sub_pos_of_lt hk).ne'
  rw [show (fun _ : Fin n => s)=(fun j => s*a j) by simp [a],physical_rho_scale hk.le a (fun _ => one_pos) s hs,rho,X,div_self Y]

/-- Actual fixed-head flat direct spectra realize each trial without any
ordering convention or fixed normalization of the dust. -/
theorem direct_positive_flat_trial_original {r l : ℕ} (hl : 0<l)
    (a : Fin r→ℝ) (ha : ∀ j,0<a j) (s : ℝ) (hs : 0<s) :
    ∃ B : ℕ, l<r+B ∧ 0<B ∧
      Tendsto (fun t : ℕ => rho (inverseFlatSpectrum a (B+t) s) l)
        atTop (𝓝 (directTrialAt a s l)) := by
  by_cases zero : r=0
  · subst r
    refine ⟨l+1,by omega,by omega,?_⟩
    rw [zero_rank_trial a s hs l]
    apply tendsto_const_nhds.congr
    intro t
    have bp : 0<(((l+1+t:ℕ):ℝ)) := by positivity
    have eq : inverseFlatSpectrum a (l+1+t) s=(fun _ => s/((l+1+t:ℕ):ℝ)) := by
      funext i
      refine Fin.addCases (fun j : Fin 0 => Fin.elim0 j) ?_ i
      intro j
      change (Fin.addCases a (fun _ : Fin (l+1+t) => s/((l+1+t:ℕ):ℝ)) :
        Fin (0+(l+1+t))→ℝ) (j.natAdd 0)=_
      simp only [Fin.addCases_right]
    rw [eq,physical_flat_rho (by omega) _ (div_pos hs bp)]
  have rp : 0<r := Nat.pos_of_ne_zero zero
  let u i := a i/s
  let σ := Tuple.sort (fun i => -u i)
  let b := u ∘ σ
  have bop : Antitone b := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -u i) h)
  have bpos (j) : 0<b j := div_pos (ha _) hs
  obtain ⟨B,lim,_⟩ := direct_positive_flat_trial rp hl b bpos bop
  let D := B+l+1
  refine ⟨D,by dsimp [D]; omega,by dsimp [D]; omega,?_⟩
  rw [direct_trial_scale a ha s hs l,←directTrial_reindex u σ l]
  have shift : Tendsto (fun i : ℕ => l+1+i) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m,fun i h => by omega⟩
  apply (lim.comp shift).congr
  intro t
  have q : B+(l+1+t)=D+t := by dsimp [D]; omega
  change rho (positiveFlatTrial b (B+(l+1+t))) l=rho (inverseFlatSpectrum a (D+t) s) l
  rw [q]
  let m := D+t
  let σ' : Equiv.Perm (Fin (r+m)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv)
  let ev := inverseFlatSpectrum a m s
  have p (j) : 0<ev j := inverse_flat_positive a ha s hs (by dsimp [m,D]; omega) j
  have eq : (fun j => s*positiveFlatTrial b m j)=ev ∘ σ' := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change s*positiveFlatTrial b m (j.castAdd m)=ev (σ' (j.castAdd m))
      simp [σ',ev,positiveFlatTrial,inverseFlatSpectrum,b,u,j.isLt]
      field_simp [hs.ne']
    · intro j
      change s*positiveFlatTrial b m (j.natAdd r)=ev (σ' (j.natAdd r))
      have no : ¬ r+j.val<r := by omega
      simp [σ',ev,positiveFlatTrial,inverseFlatSpectrum,no,div_eq_mul_inv]
  have qpos (j : Fin (r+m)) : 0<positiveFlatTrial b m j := by
    have w := congrFun eq j
    have t := p (σ' j)
    change s*positiveFlatTrial b m j=ev (σ' j) at w
    rwa [←w,mul_pos_iff_of_pos_left hs] at t
  have same := physical_rho_scale (show l≤r+m by dsimp [m,D]; omega) _ qpos s hs
  rw [eq,VolumePaper.PairEnd.rho_permute] at same
  exact same.symm

#print axioms direct_positive_flat_trial_original
end
end VolumePaper.FixedEnd
