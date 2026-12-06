import VolumePaper.PairEndFiniteFivePartition

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

theorem fiveCheck_branch (d : ℕ) (B : FiveBox) (ax : Option Axis) (l r : FiveTree)
    (hl : fiveCheck d l (fiveChild (fiveClip d B) ax true)=true)
    (hr : fiveCheck d r (fiveChild (fiveClip d B) ax false)=true) :
    fiveCheck d (.branch ax l r) B=true :=
  (@Bool.and_eq_true_iff (fiveCheck d l (fiveChild (fiveClip d B) ax true))
    (fiveCheck d r (fiveChild (fiveClip d B) ax false))).mpr ⟨hl,hr⟩

end VolumePaper.PairEnd.DirectCover.FiniteCompact
