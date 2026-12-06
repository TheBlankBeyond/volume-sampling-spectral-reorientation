import VolumePaper.PairEndSixCachedDeckPart00
import VolumePaper.PairEndSixCachedDeckPart01
import VolumePaper.PairEndSixCachedDeckPart02
import VolumePaper.PairEndSixCachedDeckPart03
import VolumePaper.PairEndSixCachedDeckPart04
import VolumePaper.PairEndSixCachedDeckPart05
import VolumePaper.PairEndSixCachedDeckPart06
import VolumePaper.PairEndSixCachedDeckPart07

namespace VolumePaper.PairEnd.SixExplicitCore.Data
open Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def certifiedSixDeck : SixFrameLookup decks := fun i=>
  (if i < 347 then (if i < 122 then (if i < 71 then certifiedSixPart00 i else certifiedSixPart01 i) else (if i < 219 then certifiedSixPart02 i else certifiedSixPart03 i)) else (if i < 491 then (if i < 409 then certifiedSixPart04 i else certifiedSixPart05 i) else (if i < 624 then certifiedSixPart06 i else certifiedSixPart07 i)))

def selectedSixIndices : List ℕ := [0,2,6,9,10,13,14,21,39,41,42,44,45,46,48,49,50,51,52,53,54,55,56,57,58,59,61,62,65,66,69,70,71,74,75,76,77,78,79,80,82,84,86,87,89,90,92,93,94,95,96,97,98,99,108,110,112,113,114,115,117,118,119,120,122,123,125,127,131,147,148,149,151,152,154,155,156,157,158,160,161,162,163,164,168,169,170,176,179,184,201,202,203,208,214,215,219,239,240,249,250,251,253,256,258,259,271,289,290,293,295,296,297,298,302,310,327,328,331,332,333,334,335,339,341,343,344,346,347,348,350,351,352,355,356,357,358,359,360,361,366,370,371,372,373,374,375,376,378,380,381,389,394,395,396,397,403,404,405,407,409,410,412,413,417,422,426,430,431,432,435,438,439,444,446,448,452,453,455,460,461,464,465,470,472,473,476,477,478,482,487,490,491,495,496,497,503,506,510,516,517,519,521,536,537,540,544,545,548,551,554,555,558,561,569,572,582,596,598,601,604,605,615,618,624,625,632,642,648,649,652,658,661,664,666,669,671,673,690,694,704,713,716,720,729,753,757]

theorem certifiedSixDeck_complete : selectedSixIndices.all (fun i=>(certifiedSixDeck i).isSome)=true := by decide +kernel

#print axioms certifiedSixDeck_complete

end VolumePaper.PairEnd.SixExplicitCore.Data
