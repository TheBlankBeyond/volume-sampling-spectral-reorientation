import VolumePaper.PairEndFiveForestCached

namespace VolumePaper.PairEnd.FiveSpectral

/-- Each premise states its literal integer box. The leaf proof cannot
force elaboration to normalize boxes from any preceding split. -/
theorem checked_binary (B L R : Box) (i : Coordinate)
    (ok : decide (left (clip B) i=L ∧ right (clip B) i=R)=true)
    (l : OriginalLower fiveDirectConstant L) (r : OriginalLower fiveDirectConstant R) :
    OriginalLower fiveDirectConstant B := by
  obtain ⟨le,re⟩ := of_decide_eq_true ok
  exact binary_assembly fiveDirectConstant B i (le ▸ l) (re ▸ r)

end VolumePaper.PairEnd.FiveSpectral
