import VolumePaper.PairEndFiveFrameExterior

namespace VolumePaper.PairEnd.FiveFrameExterior

/-- Join already checked subtrees without evaluating either subtree again. -/
theorem check_join (B : ChartBox) (i : Fin 6) (l r : Tree)
    (hl : checkTree (lower B i) l=true) (hr : checkTree (upper B i) r=true) :
    checkTree B (.branch i l r)=true :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

end VolumePaper.PairEnd.FiveFrameExterior
