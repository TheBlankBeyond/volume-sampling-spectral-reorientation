import VolumePaper.PairEndDirectTiltMiss

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

private theorem recast_orth {n N : ℕ} (h : n=N) (O : Square N) (ho : Orthogonal O) :
    Orthogonal (O.submatrix (Fin.cast h) (Fin.cast h)) := by subst N; exact ho

private theorem recast_residual {n N : ℕ} (h : n=N) (v : Fin N → ℝ) (O : Square N)
    (I : Finset (Fin N)) :
    residual (orientation (v ∘ Fin.cast h) (O.submatrix (Fin.cast h) (Fin.cast h)))
      (I.map (finCongr h.symm).toEmbedding)=residual (orientation v O) I := by
  subst N
  simp

/-- The collinear bound with successor labels for the tilted orientation. -/
theorem collinear_succ_floor {m : ℕ} (v : Fin (m+2) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (O : Square (m+2)) (ho : Orthogonal O) (I : Finset (Fin (m+2))) (card : I.card=2)
    (u w : ℝ) (norm : u^2+w^2=1) (c : I → ℝ)
    (first : ∀i : I,O i 0=c i*u) (second : ∀i : I,O i 1=c i*w) :
    v 0*v 1/(v 0*u^2+v 1*w^2)+(∑ i : Fin m, if (2 : ℕ) ≤ (i : ℕ) then v i.succ.succ else 0) ≤
      residual (orientation v O) I := by
  let h : 2+m=m+2 := by omega
  let v' := v ∘ Fin.cast h
  let O' := O.submatrix (Fin.cast h) (Fin.cast h)
  let I' := I.map (finCongr h.symm).toEmbedding
  let f (i : I') : I := ⟨Fin.cast h i.val,by
    obtain ⟨a,ha,ea⟩ := mem_map.mp i.property
    rw [←ea]
    exact ha⟩
  have i0 : Fin.cast h ((0 : Fin 2).castAdd m)=0 := Fin.ext rfl
  have i1 : Fin.cast h ((1 : Fin 2).castAdd m)=1 := by apply Fin.ext; simp
  have post (i : Fin m) : Fin.cast h (i.natAdd 2)=i.succ.succ := by
    apply Fin.ext
    simp
  have F := physical_collinear_pair v' (fun j => vp _) (fun i j e => order e) O'
    (recast_orth h O ho) I' (by simpa [I'] using card) u w norm (fun i => c (f i))
    (fun i => by simpa only [O',Matrix.submatrix_apply,i0,f] using first (f i))
    (fun i => by simpa only [O',Matrix.submatrix_apply,i1,f] using second (f i))
  simp only [v',Function.comp_apply,i0,i1,post,I',O',recast_residual] at F
  exact F

end
end VolumePaper.PairEnd

