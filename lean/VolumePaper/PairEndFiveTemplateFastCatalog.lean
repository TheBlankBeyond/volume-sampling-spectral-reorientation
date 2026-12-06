import VolumePaper.PairEndFiveTemplateFastDeckPart00
import VolumePaper.PairEndFiveTemplateFastDeckPart01
import VolumePaper.PairEndFiveTemplateFastDeckPart02
import VolumePaper.PairEndFiveTemplateFastDeckPart03
import VolumePaper.PairEndFiveTemplateFastDeckPart04
import VolumePaper.PairEndFiveTemplateFastDeckPart05
import VolumePaper.PairEndFiveTemplateFastDeckPart06
import VolumePaper.PairEndFiveTemplateFastDeckPart07

namespace VolumePaper.PairEnd.FiveTemplateFast
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def fullTable : List (Nat × Entry) := [(6,full006),(23,full023),(44,full044),(64,full064),(78,full078),(86,full086),(121,full121),(130,full130),(132,full132),(137,full137),(143,full143),(150,full150),(154,full154),(167,full167),(174,full174),(187,full187),(201,full201),(209,full209),(247,full247),(250,full250),(273,full273),(277,full277),(279,full279),(291,full291),(292,full292),(296,full296),(314,full314),(321,full321),(336,full336),(338,full338),(380,full380),(386,full386),(391,full391),(418,full418),(428,full428),(462,full462),(465,full465),(466,full466),(472,full472)]
def trainedTable : List (Nat × Entry) := [(0,trained000),(1,trained001),(3,trained003),(4,trained004),(5,trained005),(6,trained006),(7,trained007),(8,trained008),(9,trained009),(10,trained010),(11,trained011),(12,trained012),(13,trained013),(14,trained014),(15,trained015),(16,trained016),(17,trained017),(18,trained018),(19,trained019),(20,trained020),(22,trained022),(23,trained023)]

def table (trained : Bool) := if trained then trainedTable else fullTable
def lookup (trained : Bool) (idx : Nat) := (table trained).lookup idx
def checkRaw (B : FiveGroupedAnalytic.Raw.Box) (trained : Bool) (idx : Nat) (m n : ℤ) : Bool :=
  match lookup trained idx with
  | none => false
  | some e => checkRows B m n e.rows

end VolumePaper.PairEnd.FiveTemplateFast
