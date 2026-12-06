import VolumePaper.PairEndDirectRepeated

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- A pair outside the tilted pivot sees only one linear combination of
the leading axes. The best possible captured head direction leaves the
weighted harmonic residual, in addition to the tail after its two atoms. -/
theorem physical_collinear_pair {m : ℕ} (v : Fin (2+m) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (O : Square (2+m)) (ho : Orthogonal O) (I : Finset (Fin (2+m))) (card : I.card=2)
    (u w : ℝ) (norm : u^2+w^2=1) (c : I → ℝ)
    (first : ∀i : I,O i ((0 : Fin 2).castAdd m)=c i*u)
    (second : ∀i : I,O i ((1 : Fin 2).castAdd m)=c i*w) :
    let a := v ((0 : Fin 2).castAdd m)
    let b := v ((1 : Fin 2).castAdd m)
    a*b/(a*u^2+b*w^2)+(∑ i : Fin m, if (2 : ℕ) ≤ (i : ℕ) then v (i.natAdd 2) else 0) ≤
      residual (orientation v O) I := by
  let i₀ := (0 : Fin 2).castAdd m
  let i₁ := (1 : Fin 2).castAdd m
  let a := v i₀
  let b := v i₁
  let D := a*u^2+b*w^2
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have dp : 0<D := by
    have low := lt_min ap bp
    have p := mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg u)
    have q := mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg w)
    dsimp [D]
    nlinarith only [low,p,q,congrArg (fun z => min a b*z) norm]
  have ne : i₀≠i₁ := by intro h; have := congrArg Fin.val h; change (0:ℕ)=1 at this; omega
  obtain ⟨C,errors⟩ := physical_row_errors v vp O ho I
  have floor := physical_tail_plus_head_all v vp order O ho I card
  simp only [errors,Fin.sum_univ_two] at floor
  let err (j z : Fin (2+m)) := v z*((if j=z then 1 else 0)-(∑i : I,C j i*O i z))^2
  have lo j : err j i₀+err j i₁≤∑z,err j z := by
    rw [Fin.sum_univ_add,Fin.sum_univ_two]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => mul_nonneg (vp _).le (sq_nonneg _)))
  let Z j := ∑i : I,C j i*c i
  have proj₀ j : (∑i : I,C j i*O i i₀)=Z j*u := by
    simp only [i₀,first,←mul_assoc,←sum_mul,Z]
  have proj₁ j : (∑i : I,C j i*O i i₁)=Z j*w := by
    simp only [i₁,second,←mul_assoc,←sum_mul,Z]
  have h0 : a*b*w^2/D≤err i₀ i₀+err i₀ i₁ := by
    simp only [err,if_pos rfl,if_neg ne,proj₀,proj₁,zero_sub,neg_sq]
    change a*b*w^2/D≤a*(1-Z i₀*u)^2+b*(Z i₀*w)^2
    rw [div_le_iff₀ dp]
    have ex : (a*(1-Z i₀*u)^2+b*(Z i₀*w)^2)*D-a*b*w^2=(a*u-Z i₀*D)^2 := by dsimp [D]; ring
    linarith only [ex,sq_nonneg (a*u-Z i₀*D)]
  have h1 : a*b*u^2/D≤err i₁ i₀+err i₁ i₁ := by
    simp only [err,if_pos rfl,if_neg ne.symm,proj₀,proj₁,zero_sub,neg_sq]
    change a*b*u^2/D≤a*(Z i₁*u)^2+b*(1-Z i₁*w)^2
    rw [div_le_iff₀ dp]
    have ex : (a*(Z i₁*u)^2+b*(1-Z i₁*w)^2)*D-a*b*u^2=(b*w-Z i₁*D)^2 := by dsimp [D]; ring
    linarith only [ex,sq_nonneg (b*w-Z i₁*D)]
  have sum : a*b*w^2/D+a*b*u^2/D=a*b/D := by rw [←add_div,←mul_add,add_comm (w^2),norm,mul_one]
  change (∑z,err i₀ z)+(∑z,err i₁ z)+_≤_ at floor
  change a*b/D+_≤_
  rw [←sum]
  exact (add_le_add (add_le_add (h0.trans (lo _)) (h1.trans (lo _))) le_rfl).trans floor

end
end VolumePaper.PairEnd

