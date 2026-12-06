import VolumePaper.FrameModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace VolumePaper.MultiEnd

/-- The eigenvalue order used by the finite inverse construction. In the
active space the s strongest inverse tail axes come first, followed by
the first r heads. The inactive space lists the reserve, the l isolated
heads, and the isolated tails. -/
def inverseLabel {k m r l s : ℕ} (hr : r+l≤k) (hs : s≤m) :
    (Fin (s+r) ⊕ Fin ((k-r-l)+(l+(m-s)))) → Fin (k+m)
  | .inl i => if h : i.val<s then ⟨k+i.val,by omega⟩ else ⟨i.val-s,by omega⟩
  | .inr i => if h : i.val<k-r-l then ⟨r+i.val,by omega⟩
    else if h' : i.val-(k-r-l)<l then ⟨k-l+(i.val-(k-r-l)),by omega⟩
    else ⟨k+s+(i.val-(k-r-l)-l),by omega⟩

theorem inverseLabel_bijective {k m r l s : ℕ} (hr : r+l≤k) (hs : s≤m) :
    Function.Bijective (inverseLabel hr hs) := by
  constructor
  · intro z w eq
    have val := congrArg (fun i : Fin (k+m) => i.val) eq
    cases z with
    | inl x =>
      cases w with
      | inl y =>
        apply congrArg Sum.inl
        apply Fin.ext
        by_cases hx : x.val<s <;> by_cases hy : y.val<s <;> simp [inverseLabel,hx,hy] at val <;> omega
      | inr y =>
        by_cases hx : x.val<s <;> by_cases hy : y.val<k-r-l <;>
          by_cases hb : y.val-(k-r-l)<l <;> simp [inverseLabel,hx,hy,hb] at val <;> omega
    | inr x =>
      cases w with
      | inl y =>
        by_cases hx : x.val<k-r-l <;> by_cases ha : x.val-(k-r-l)<l <;>
          by_cases hy : y.val<s <;> simp [inverseLabel,hx,ha,hy] at val <;> omega
      | inr y =>
        apply congrArg Sum.inr
        apply Fin.ext
        by_cases hx : x.val<k-r-l <;> by_cases hy : y.val<k-r-l <;>
          by_cases ha : x.val-(k-r-l)<l <;> by_cases hb : y.val-(k-r-l)<l <;>
          simp [inverseLabel,hx,hy,ha,hb] at val <;> omega
  · intro z
    by_cases top : z.val<r
    · refine ⟨.inl ⟨s+z.val,by omega⟩,Fin.ext ?_⟩
      simp [inverseLabel]
    by_cases reserve : z.val<k-l
    · refine ⟨.inr ⟨z.val-r,by omega⟩,Fin.ext ?_⟩
      simp [inverseLabel,show z.val-r<k-r-l by omega]
      omega
    by_cases small : z.val<k
    · refine ⟨.inr ⟨k-r-l+(z.val-(k-l)),by omega⟩,Fin.ext ?_⟩
      simp [inverseLabel,show ¬ k-r-l+(z.val-(k-l))<k-r-l by omega,
        show z.val-(k-l)<l by omega]
      omega
    by_cases active : z.val<k+s
    · refine ⟨.inl ⟨z.val-k,by omega⟩,Fin.ext ?_⟩
      simp [inverseLabel,show z.val-k<s by omega]
      omega
    · refine ⟨.inr ⟨k-r-l+l+(z.val-(k+s)),by omega⟩,Fin.ext ?_⟩
      simp [inverseLabel,show ¬k-r-l+l+(z.val-(k+s))<k-r-l by omega,
        show ¬k-r-l+l+(z.val-(k+s))-(k-r-l)<l by omega]
      omega

noncomputable def inverseLabelEquiv {k m r l s : ℕ} (hr : r+l≤k) (hs : s≤m) :
    (Fin (s+r) ⊕ Fin ((k-r-l)+(l+(m-s)))) ≃ Fin (k+m) :=
  Equiv.ofBijective (inverseLabel hr hs) (inverseLabel_bijective hr hs)

end VolumePaper.MultiEnd
