import VolumePaper.PairEndOnsetData0
import VolumePaper.PairEndOnsetData1
import VolumePaper.PairEndOnsetData2
import VolumePaper.PairEndOnsetData3
import VolumePaper.PairEndOnsetData4
import VolumePaper.PairEndOnsetData5
import VolumePaper.PairEndOnsetData6
import VolumePaper.PairEndOnsetData7
import VolumePaper.PairEndOnsetData8
import VolumePaper.PairEndOnsetData9
import VolumePaper.PairEndOnsetData10
import VolumePaper.PairEndOnsetData11
import VolumePaper.PairEndOnsetData12
import VolumePaper.PairEndOnsetData13
import VolumePaper.PairEndOnsetData14
import VolumePaper.PairEndOnsetData15
import VolumePaper.PairEndOnsetData16
import VolumePaper.PairEndOnsetData17
import VolumePaper.PairEndOnsetData18
import VolumePaper.PairEndOnsetData19
import VolumePaper.PairEndOnsetData20
import VolumePaper.PairEndOnsetData21
import VolumePaper.PairEndOnsetData22
import VolumePaper.PairEndOnsetData23
import VolumePaper.PairEndOnsetData24
import VolumePaper.PairEndOnsetData25
import VolumePaper.PairEndOnsetData26
import VolumePaper.PairEndOnsetData27
import VolumePaper.PairEndOnsetData28
import VolumePaper.PairEndOnsetData29
import VolumePaper.PairEndOnsetData30
import VolumePaper.PairEndOnsetData31
import VolumePaper.PairEndOnsetData32
import VolumePaper.PairEndOnsetData33
import VolumePaper.PairEndOnsetData34
import VolumePaper.PairEndOnsetData35
import VolumePaper.PairEndOnsetData36
import VolumePaper.PairEndOnsetData37
import VolumePaper.PairEndOnsetData38
import VolumePaper.PairEndOnsetData39
import VolumePaper.PairEndOnsetData40
import VolumePaper.PairEndOnsetData41
import VolumePaper.PairEndOnsetData42
import VolumePaper.PairEndOnsetData43
import VolumePaper.PairEndOnsetData44
import VolumePaper.PairEndOnsetData45
import VolumePaper.PairEndOnsetData46
import VolumePaper.PairEndOnsetData47
import VolumePaper.PairEndOnsetData48
import VolumePaper.PairEndOnsetData49
import VolumePaper.PairEndOnsetData50
import VolumePaper.PairEndOnsetData51
import VolumePaper.PairEndOnsetData52
import VolumePaper.PairEndOnsetData53
import VolumePaper.PairEndOnsetData54
import VolumePaper.PairEndOnsetData55
import VolumePaper.PairEndOnsetData56
import VolumePaper.PairEndOnsetData57
import VolumePaper.PairEndOnsetData58
import VolumePaper.PairEndOnsetData59
import VolumePaper.PairEndOnsetData60
import VolumePaper.PairEndOnsetData61
import VolumePaper.PairEndOnsetData62
import VolumePaper.PairEndOnsetData63
import VolumePaper.PairEndOnsetData64
import VolumePaper.PairEndOnsetData65
import VolumePaper.PairEndOnsetData66
import VolumePaper.PairEndOnsetData67
import VolumePaper.PairEndOnsetData68
import VolumePaper.PairEndOnsetData69
import VolumePaper.PairEndOnsetData70
import VolumePaper.PairEndOnsetData71

namespace VolumePaper.PairEnd.DirectCover.Onset.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def treeSlab1LLRL : Tree := .branch .b treeSlab1LLRLL treeSlab1LLRLR
theorem validSlab1LLRL : check treeSlab1LLRL ⟨250000000,500000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LLRLL,validSlab1LLRLR⟩

def treeSlab1LLR : Tree := .branch .j treeSlab1LLRL treeSlab1LLRR
theorem validSlab1LLR : check treeSlab1LLR ⟨250000000,500000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LLRL,validSlab1LLRR⟩

def treeSlab1LL : Tree := .branch .a treeSlab1LLL treeSlab1LLR
theorem validSlab1LL : check treeSlab1LL ⟨250000000,500000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LLL,validSlab1LLR⟩

def treeSlab1LRLR : Tree := .branch .h treeSlab1LRLRL treeSlab1LRLRR
theorem validSlab1LRLR : check treeSlab1LRLR ⟨375000000,500000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRLRL,validSlab1LRLRR⟩

def treeSlab1LRL : Tree := .branch .b treeSlab1LRLL treeSlab1LRLR
theorem validSlab1LRL : check treeSlab1LRL ⟨250000000,500000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRLL,validSlab1LRLR⟩

def treeSlab1LRRLLR : Tree := .branch .j treeSlab1LRRLLRL treeSlab1LRRLLRR
theorem validSlab1LRRLLR : check treeSlab1LRRLLR ⟨250000000,375000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLLRL,validSlab1LRRLLRR⟩

def treeSlab1LRRLL : Tree := .branch .h treeSlab1LRRLLL treeSlab1LRRLLR
theorem validSlab1LRRLL : check treeSlab1LRRLL ⟨250000000,375000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLLL,validSlab1LRRLLR⟩

def treeSlab1LRRLRLLL : Tree := .branch .b treeSlab1LRRLRLLLL treeSlab1LRRLRLLLR
theorem validSlab1LRRLRLLL : check treeSlab1LRRLRLLL ⟨375000000,500000000,250000000,375000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRLLLL,validSlab1LRRLRLLLR⟩

def treeSlab1LRRLRLL : Tree := .branch .j treeSlab1LRRLRLLL treeSlab1LRRLRLLR
theorem validSlab1LRRLRLL : check treeSlab1LRRLRLL ⟨375000000,500000000,250000000,375000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRLLL,validSlab1LRRLRLLR⟩

def treeSlab1LRRLRL : Tree := .branch .a treeSlab1LRRLRLL treeSlab1LRRLRLR
theorem validSlab1LRRLRL : check treeSlab1LRRLRL ⟨375000000,500000000,250000000,375000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRLL,validSlab1LRRLRLR⟩

def treeSlab1LRRLRRLLL : Tree := .branch .h treeSlab1LRRLRRLLLL treeSlab1LRRLRRLLLR
theorem validSlab1LRRLRRLLL : check treeSlab1LRRLRRLLL ⟨375000000,437500000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRLLLL,validSlab1LRRLRRLLLR⟩

def treeSlab1LRRLRRLLR : Tree := .branch .h treeSlab1LRRLRRLLRL treeSlab1LRRLRRLLRR
theorem validSlab1LRRLRRLLR : check treeSlab1LRRLRRLLR ⟨437500000,500000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRLLRL,validSlab1LRRLRRLLRR⟩

def treeSlab1LRRLRRLL : Tree := .branch .b treeSlab1LRRLRRLLL treeSlab1LRRLRRLLR
theorem validSlab1LRRLRRLL : check treeSlab1LRRLRRLL ⟨375000000,500000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRLLL,validSlab1LRRLRRLLR⟩

def treeSlab1LRRLRRL : Tree := .branch .j treeSlab1LRRLRRLL treeSlab1LRRLRRLR
theorem validSlab1LRRLRRL : check treeSlab1LRRLRRL ⟨375000000,500000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRLL,validSlab1LRRLRRLR⟩

def treeSlab1LRRLRRRL : Tree := .branch .b treeSlab1LRRLRRRLL treeSlab1LRRLRRRLR
theorem validSlab1LRRLRRRL : check treeSlab1LRRLRRRL ⟨375000000,500000000,375000000,500000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRRLL,validSlab1LRRLRRRLR⟩

def treeSlab1LRRLRRR : Tree := .branch .j treeSlab1LRRLRRRL treeSlab1LRRLRRRR
theorem validSlab1LRRLRRR : check treeSlab1LRRLRRR ⟨375000000,500000000,375000000,500000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRRL,validSlab1LRRLRRRR⟩

def treeSlab1LRRLRR : Tree := .branch .a treeSlab1LRRLRRL treeSlab1LRRLRRR
theorem validSlab1LRRLRR : check treeSlab1LRRLRR ⟨375000000,500000000,375000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRL,validSlab1LRRLRRR⟩

def treeSlab1LRRLR : Tree := .branch .h treeSlab1LRRLRL treeSlab1LRRLRR
theorem validSlab1LRRLR : check treeSlab1LRRLR ⟨375000000,500000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRL,validSlab1LRRLRR⟩

def treeSlab1LRRL : Tree := .branch .b treeSlab1LRRLL treeSlab1LRRLR
theorem validSlab1LRRL : check treeSlab1LRRL ⟨250000000,500000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLL,validSlab1LRRLR⟩

def treeSlab1LRR : Tree := .branch .j treeSlab1LRRL treeSlab1LRRR
theorem validSlab1LRR : check treeSlab1LRR ⟨250000000,500000000,250000000,500000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRL,validSlab1LRRR⟩

def treeSlab1LR : Tree := .branch .a treeSlab1LRL treeSlab1LRR
theorem validSlab1LR : check treeSlab1LR ⟨250000000,500000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRL,validSlab1LRR⟩

def treeSlab1L : Tree := .branch .h treeSlab1LL treeSlab1LR
theorem validSlab1L : check treeSlab1L ⟨250000000,500000000,0,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LL,validSlab1LR⟩

def treeSlab1RLLL : Tree := .branch .h treeSlab1RLLLL treeSlab1RLLLR
theorem validSlab1RLLL : check treeSlab1RLLL ⟨250000000,375000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLLL,validSlab1RLLLR⟩

def treeSlab1RLLRLR : Tree := .branch .j treeSlab1RLLRLRL treeSlab1RLLRLRR
theorem validSlab1RLLRLR : check treeSlab1RLLRLR ⟨375000000,500000000,500000000,625000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRLRL,validSlab1RLLRLRR⟩

def treeSlab1RLLRL : Tree := .branch .a treeSlab1RLLRLL treeSlab1RLLRLR
theorem validSlab1RLLRL : check treeSlab1RLLRL ⟨375000000,500000000,500000000,625000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRLL,validSlab1RLLRLR⟩

def treeSlab1RLLRRRL : Tree := .branch .b treeSlab1RLLRRRLL treeSlab1RLLRRRLR
theorem validSlab1RLLRRRL : check treeSlab1RLLRRRL ⟨375000000,500000000,625000000,750000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRRRLL,validSlab1RLLRRRLR⟩

def treeSlab1RLLRRRRR : Tree := .branch .h treeSlab1RLLRRRRRL treeSlab1RLLRRRRRR
theorem validSlab1RLLRRRRR : check treeSlab1RLLRRRRR ⟨437500000,500000000,625000000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRRRRRL,validSlab1RLLRRRRRR⟩

def treeSlab1RLLRRRR : Tree := .branch .b treeSlab1RLLRRRRL treeSlab1RLLRRRRR
theorem validSlab1RLLRRRR : check treeSlab1RLLRRRR ⟨375000000,500000000,625000000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRRRRL,validSlab1RLLRRRRR⟩

def treeSlab1RLLRRR : Tree := .branch .j treeSlab1RLLRRRL treeSlab1RLLRRRR
theorem validSlab1RLLRRR : check treeSlab1RLLRRR ⟨375000000,500000000,625000000,750000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRRRL,validSlab1RLLRRRR⟩

def treeSlab1RLLRR : Tree := .branch .a treeSlab1RLLRRL treeSlab1RLLRRR
theorem validSlab1RLLRR : check treeSlab1RLLRR ⟨375000000,500000000,625000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRRL,validSlab1RLLRRR⟩

def treeSlab1RLLR : Tree := .branch .h treeSlab1RLLRL treeSlab1RLLRR
theorem validSlab1RLLR : check treeSlab1RLLR ⟨375000000,500000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRL,validSlab1RLLRR⟩

def treeSlab1RLL : Tree := .branch .b treeSlab1RLLL treeSlab1RLLR
theorem validSlab1RLL : check treeSlab1RLL ⟨250000000,500000000,500000000,750000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLL,validSlab1RLLR⟩

def treeSlab1RLRLLLLR : Tree := .branch .h treeSlab1RLRLLLLRL treeSlab1RLRLLLLRR
theorem validSlab1RLRLLLLR : check treeSlab1RLRLLLLR ⟨312500000,375000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLLLRL,validSlab1RLRLLLLRR⟩

def treeSlab1RLRLLLL : Tree := .branch .b treeSlab1RLRLLLLL treeSlab1RLRLLLLR
theorem validSlab1RLRLLLL : check treeSlab1RLRLLLL ⟨250000000,375000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLLLL,validSlab1RLRLLLLR⟩

def treeSlab1RLRLLL : Tree := .branch .j treeSlab1RLRLLLL treeSlab1RLRLLLR
theorem validSlab1RLRLLL : check treeSlab1RLRLLL ⟨250000000,375000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLLL,validSlab1RLRLLLR⟩

def treeSlab1RLRLLRR : Tree := .branch .b treeSlab1RLRLLRRL treeSlab1RLRLLRRR
theorem validSlab1RLRLLRR : check treeSlab1RLRLLRR ⟨250000000,375000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLRRL,validSlab1RLRLLRRR⟩

def treeSlab1RLRLLR : Tree := .branch .j treeSlab1RLRLLRL treeSlab1RLRLLRR
theorem validSlab1RLRLLR : check treeSlab1RLRLLR ⟨250000000,375000000,625000000,750000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLRL,validSlab1RLRLLRR⟩

def treeSlab1RLRLL : Tree := .branch .h treeSlab1RLRLLL treeSlab1RLRLLR
theorem validSlab1RLRLL : check treeSlab1RLRLL ⟨250000000,375000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLL,validSlab1RLRLLR⟩

def treeSlab1RLRLRLLLLL : Tree := .branch .a treeSlab1RLRLRLLLLLL treeSlab1RLRLRLLLLLR
theorem validSlab1RLRLRLLLLL : check treeSlab1RLRLRLLLLL ⟨375000000,437500000,500000000,562500000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLLLLL,validSlab1RLRLRLLLLLR⟩

def treeSlab1RLRLRLLLLR : Tree := .branch .a treeSlab1RLRLRLLLLRL treeSlab1RLRLRLLLLRR
theorem validSlab1RLRLRLLLLR : check treeSlab1RLRLRLLLLR ⟨375000000,437500000,562500000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLLLRL,validSlab1RLRLRLLLLRR⟩

def treeSlab1RLRLRLLLL : Tree := .branch .h treeSlab1RLRLRLLLLL treeSlab1RLRLRLLLLR
theorem validSlab1RLRLRLLLL : check treeSlab1RLRLRLLLL ⟨375000000,437500000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLLLL,validSlab1RLRLRLLLLR⟩

def treeSlab1RLRLRLLLR : Tree := .branch .h treeSlab1RLRLRLLLRL treeSlab1RLRLRLLLRR
theorem validSlab1RLRLRLLLR : check treeSlab1RLRLRLLLR ⟨437500000,500000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLLRL,validSlab1RLRLRLLLRR⟩

def treeSlab1RLRLRLLL : Tree := .branch .b treeSlab1RLRLRLLLL treeSlab1RLRLRLLLR
theorem validSlab1RLRLRLLL : check treeSlab1RLRLRLLL ⟨375000000,500000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLLL,validSlab1RLRLRLLLR⟩

def treeSlab1RLRLRLLRL : Tree := .branch .h treeSlab1RLRLRLLRLL treeSlab1RLRLRLLRLR
theorem validSlab1RLRLRLLRL : check treeSlab1RLRLRLLRL ⟨375000000,437500000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRLL,validSlab1RLRLRLLRLR⟩

def treeSlab1RLRLRLLRRRRL : Tree := .branch .b treeSlab1RLRLRLLRRRRLL treeSlab1RLRLRLLRRRRLR
theorem validSlab1RLRLRLLRRRRL : check treeSlab1RLRLRLLRRRRL ⟨437500000,500000000,562500000,625000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRRRRLL,validSlab1RLRLRLLRRRRLR⟩

def treeSlab1RLRLRLLRRRR : Tree := .branch .j treeSlab1RLRLRLLRRRRL treeSlab1RLRLRLLRRRRR
theorem validSlab1RLRLRLLRRRR : check treeSlab1RLRLRLLRRRR ⟨437500000,500000000,562500000,625000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRRRRL,validSlab1RLRLRLLRRRRR⟩

def treeSlab1RLRLRLLRRR : Tree := .branch .a treeSlab1RLRLRLLRRRL treeSlab1RLRLRLLRRRR
theorem validSlab1RLRLRLLRRR : check treeSlab1RLRLRLLRRR ⟨437500000,500000000,562500000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRRRL,validSlab1RLRLRLLRRRR⟩

def treeSlab1RLRLRLLRR : Tree := .branch .h treeSlab1RLRLRLLRRL treeSlab1RLRLRLLRRR
theorem validSlab1RLRLRLLRR : check treeSlab1RLRLRLLRR ⟨437500000,500000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRRL,validSlab1RLRLRLLRRR⟩

def treeSlab1RLRLRLLR : Tree := .branch .b treeSlab1RLRLRLLRL treeSlab1RLRLRLLRR
theorem validSlab1RLRLRLLR : check treeSlab1RLRLRLLR ⟨375000000,500000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRL,validSlab1RLRLRLLRR⟩

def treeSlab1RLRLRLL : Tree := .branch .j treeSlab1RLRLRLLL treeSlab1RLRLRLLR
theorem validSlab1RLRLRLL : check treeSlab1RLRLRLL ⟨375000000,500000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLL,validSlab1RLRLRLLR⟩

def treeSlab1RLRLRLRLR : Tree := .branch .h treeSlab1RLRLRLRLRL treeSlab1RLRLRLRLRR
theorem validSlab1RLRLRLRLR : check treeSlab1RLRLRLRLR ⟨437500000,500000000,500000000,625000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRLRL,validSlab1RLRLRLRLRR⟩

def treeSlab1RLRLRLRL : Tree := .branch .b treeSlab1RLRLRLRLL treeSlab1RLRLRLRLR
theorem validSlab1RLRLRLRL : check treeSlab1RLRLRLRL ⟨375000000,500000000,500000000,625000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRLL,validSlab1RLRLRLRLR⟩

def treeSlab1RLRLRLRRRR : Tree := .branch .a treeSlab1RLRLRLRRRRL treeSlab1RLRLRLRRRRR
theorem validSlab1RLRLRLRRRR : check treeSlab1RLRLRLRRRR ⟨437500000,500000000,562500000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRRRRL,validSlab1RLRLRLRRRRR⟩

def treeSlab1RLRLRLRRR : Tree := .branch .h treeSlab1RLRLRLRRRL treeSlab1RLRLRLRRRR
theorem validSlab1RLRLRLRRR : check treeSlab1RLRLRLRRR ⟨437500000,500000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRRRL,validSlab1RLRLRLRRRR⟩

def treeSlab1RLRLRLRR : Tree := .branch .b treeSlab1RLRLRLRRL treeSlab1RLRLRLRRR
theorem validSlab1RLRLRLRR : check treeSlab1RLRLRLRR ⟨375000000,500000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRRL,validSlab1RLRLRLRRR⟩

def treeSlab1RLRLRLR : Tree := .branch .j treeSlab1RLRLRLRL treeSlab1RLRLRLRR
theorem validSlab1RLRLRLR : check treeSlab1RLRLRLR ⟨375000000,500000000,500000000,625000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRL,validSlab1RLRLRLRR⟩

def treeSlab1RLRLRL : Tree := .branch .a treeSlab1RLRLRLL treeSlab1RLRLRLR
theorem validSlab1RLRLRL : check treeSlab1RLRLRL ⟨375000000,500000000,500000000,625000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLL,validSlab1RLRLRLR⟩

def treeSlab1RLRLRRLLL : Tree := .branch .h treeSlab1RLRLRRLLLL treeSlab1RLRLRRLLLR
theorem validSlab1RLRLRRLLL : check treeSlab1RLRLRRLLL ⟨375000000,437500000,625000000,750000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLLLL,validSlab1RLRLRRLLLR⟩

def treeSlab1RLRLRRLLR : Tree := .branch .h treeSlab1RLRLRRLLRL treeSlab1RLRLRRLLRR
theorem validSlab1RLRLRRLLR : check treeSlab1RLRLRRLLR ⟨437500000,500000000,625000000,750000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLLRL,validSlab1RLRLRRLLRR⟩

def treeSlab1RLRLRRLL : Tree := .branch .b treeSlab1RLRLRRLLL treeSlab1RLRLRRLLR
theorem validSlab1RLRLRRLL : check treeSlab1RLRLRRLL ⟨375000000,500000000,625000000,750000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLLL,validSlab1RLRLRRLLR⟩

def treeSlab1RLRLRRLRLLR : Tree := .branch .j treeSlab1RLRLRRLRLLRL treeSlab1RLRLRRLRLLRR
theorem validSlab1RLRLRRLRLLR : check treeSlab1RLRLRRLRLLR ⟨375000000,437500000,625000000,687500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRLLRL,validSlab1RLRLRRLRLLRR⟩

def treeSlab1RLRLRRLRLL : Tree := .branch .a treeSlab1RLRLRRLRLLL treeSlab1RLRLRRLRLLR
theorem validSlab1RLRLRRLRLL : check treeSlab1RLRLRRLRLL ⟨375000000,437500000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRLLL,validSlab1RLRLRRLRLLR⟩

def treeSlab1RLRLRRLRLR : Tree := .branch .a treeSlab1RLRLRRLRLRL treeSlab1RLRLRRLRLRR
theorem validSlab1RLRLRRLRLR : check treeSlab1RLRLRRLRLR ⟨375000000,437500000,687500000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRLRL,validSlab1RLRLRRLRLRR⟩

def treeSlab1RLRLRRLRL : Tree := .branch .h treeSlab1RLRLRRLRLL treeSlab1RLRLRRLRLR
theorem validSlab1RLRLRRLRL : check treeSlab1RLRLRRLRL ⟨375000000,437500000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRLL,validSlab1RLRLRRLRLR⟩

def treeSlab1RLRLRRLRRLLL : Tree := .branch .b treeSlab1RLRLRRLRRLLLL treeSlab1RLRLRRLRRLLLR
theorem validSlab1RLRLRRLRRLLL : check treeSlab1RLRLRRLRRLLL ⟨437500000,500000000,625000000,687500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRLLLL,validSlab1RLRLRRLRRLLLR⟩

def treeSlab1RLRLRRLRRLL : Tree := .branch .j treeSlab1RLRLRRLRRLLL treeSlab1RLRLRRLRRLLR
theorem validSlab1RLRLRRLRRLL : check treeSlab1RLRLRRLRRLL ⟨437500000,500000000,625000000,687500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRLLL,validSlab1RLRLRRLRRLLR⟩

def treeSlab1RLRLRRLRRLRLR : Tree := .branch .h treeSlab1RLRLRRLRRLRLRL treeSlab1RLRLRRLRRLRLRR
theorem validSlab1RLRLRRLRRLRLR : check treeSlab1RLRLRRLRRLRLR ⟨468750000,500000000,625000000,687500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRLRLRL,validSlab1RLRLRRLRRLRLRR⟩

def treeSlab1RLRLRRLRRLRL : Tree := .branch .b treeSlab1RLRLRRLRRLRLL treeSlab1RLRLRRLRRLRLR
theorem validSlab1RLRLRRLRRLRL : check treeSlab1RLRLRRLRRLRL ⟨437500000,500000000,625000000,687500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRLRLL,validSlab1RLRLRRLRRLRLR⟩

def treeSlab1RLRLRRLRRLR : Tree := .branch .j treeSlab1RLRLRRLRRLRL treeSlab1RLRLRRLRRLRR
theorem validSlab1RLRLRRLRRLR : check treeSlab1RLRLRRLRRLR ⟨437500000,500000000,625000000,687500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRLRL,validSlab1RLRLRRLRRLRR⟩

def treeSlab1RLRLRRLRRL : Tree := .branch .a treeSlab1RLRLRRLRRLL treeSlab1RLRLRRLRRLR
theorem validSlab1RLRLRRLRRL : check treeSlab1RLRLRRLRRL ⟨437500000,500000000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRLL,validSlab1RLRLRRLRRLR⟩

def treeSlab1RLRLRRLRRRLLR : Tree := .branch .h treeSlab1RLRLRRLRRRLLRL treeSlab1RLRLRRLRRRLLRR
theorem validSlab1RLRLRRLRRRLLR : check treeSlab1RLRLRRLRRRLLR ⟨468750000,500000000,687500000,750000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRRLLRL,validSlab1RLRLRRLRRRLLRR⟩

def treeSlab1RLRLRRLRRRLL : Tree := .branch .b treeSlab1RLRLRRLRRRLLL treeSlab1RLRLRRLRRRLLR
theorem validSlab1RLRLRRLRRRLL : check treeSlab1RLRLRRLRRRLL ⟨437500000,500000000,687500000,750000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRRLLL,validSlab1RLRLRRLRRRLLR⟩

def treeSlab1RLRLRRLRRRL : Tree := .branch .j treeSlab1RLRLRRLRRRLL treeSlab1RLRLRRLRRRLR
theorem validSlab1RLRLRRLRRRL : check treeSlab1RLRLRRLRRRL ⟨437500000,500000000,687500000,750000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRRLL,validSlab1RLRLRRLRRRLR⟩

def treeSlab1RLRLRRLRRRRL : Tree := .branch .b treeSlab1RLRLRRLRRRRLL treeSlab1RLRLRRLRRRRLR
theorem validSlab1RLRLRRLRRRRL : check treeSlab1RLRLRRLRRRRL ⟨437500000,500000000,687500000,750000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRRRLL,validSlab1RLRLRRLRRRRLR⟩

def treeSlab1RLRLRRLRRRR : Tree := .branch .j treeSlab1RLRLRRLRRRRL treeSlab1RLRLRRLRRRRR
theorem validSlab1RLRLRRLRRRR : check treeSlab1RLRLRRLRRRR ⟨437500000,500000000,687500000,750000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRRRL,validSlab1RLRLRRLRRRRR⟩

def treeSlab1RLRLRRLRRR : Tree := .branch .a treeSlab1RLRLRRLRRRL treeSlab1RLRLRRLRRRR
theorem validSlab1RLRLRRLRRR : check treeSlab1RLRLRRLRRR ⟨437500000,500000000,687500000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRRL,validSlab1RLRLRRLRRRR⟩

def treeSlab1RLRLRRLRR : Tree := .branch .h treeSlab1RLRLRRLRRL treeSlab1RLRLRRLRRR
theorem validSlab1RLRLRRLRR : check treeSlab1RLRLRRLRR ⟨437500000,500000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRL,validSlab1RLRLRRLRRR⟩

def treeSlab1RLRLRRLR : Tree := .branch .b treeSlab1RLRLRRLRL treeSlab1RLRLRRLRR
theorem validSlab1RLRLRRLR : check treeSlab1RLRLRRLR ⟨375000000,500000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRL,validSlab1RLRLRRLRR⟩

def treeSlab1RLRLRRL : Tree := .branch .j treeSlab1RLRLRRLL treeSlab1RLRLRRLR
theorem validSlab1RLRLRRL : check treeSlab1RLRLRRL ⟨375000000,500000000,625000000,750000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLL,validSlab1RLRLRRLR⟩

def treeSlab1RLRLRRRRRLL : Tree := .branch .j treeSlab1RLRLRRRRRLLL treeSlab1RLRLRRRRRLLR
theorem validSlab1RLRLRRRRRLL : check treeSlab1RLRLRRRRRLL ⟨437500000,500000000,625000000,687500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRRRRLLL,validSlab1RLRLRRRRRLLR⟩

def treeSlab1RLRLRRRRRL : Tree := .branch .a treeSlab1RLRLRRRRRLL treeSlab1RLRLRRRRRLR
theorem validSlab1RLRLRRRRRL : check treeSlab1RLRLRRRRRL ⟨437500000,500000000,625000000,687500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRRRRLL,validSlab1RLRLRRRRRLR⟩

def treeSlab1RLRLRRRRR : Tree := .branch .h treeSlab1RLRLRRRRRL treeSlab1RLRLRRRRRR
theorem validSlab1RLRLRRRRR : check treeSlab1RLRLRRRRR ⟨437500000,500000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRRRRL,validSlab1RLRLRRRRRR⟩

def treeSlab1RLRLRRRR : Tree := .branch .b treeSlab1RLRLRRRRL treeSlab1RLRLRRRRR
theorem validSlab1RLRLRRRR : check treeSlab1RLRLRRRR ⟨375000000,500000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRRRL,validSlab1RLRLRRRRR⟩

def treeSlab1RLRLRRR : Tree := .branch .j treeSlab1RLRLRRRL treeSlab1RLRLRRRR
theorem validSlab1RLRLRRR : check treeSlab1RLRLRRR ⟨375000000,500000000,625000000,750000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRRL,validSlab1RLRLRRRR⟩

def treeSlab1RLRLRR : Tree := .branch .a treeSlab1RLRLRRL treeSlab1RLRLRRR
theorem validSlab1RLRLRR : check treeSlab1RLRLRR ⟨375000000,500000000,625000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRL,validSlab1RLRLRRR⟩

def treeSlab1RLRLR : Tree := .branch .h treeSlab1RLRLRL treeSlab1RLRLRR
theorem validSlab1RLRLR : check treeSlab1RLRLR ⟨375000000,500000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRL,validSlab1RLRLRR⟩

def treeSlab1RLRL : Tree := .branch .b treeSlab1RLRLL treeSlab1RLRLR
theorem validSlab1RLRL : check treeSlab1RLRL ⟨250000000,500000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLL,validSlab1RLRLR⟩

def treeSlab1RLR : Tree := .branch .j treeSlab1RLRL treeSlab1RLRR
theorem validSlab1RLR : check treeSlab1RLR ⟨250000000,500000000,500000000,750000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRL,validSlab1RLRR⟩

def treeSlab1RL : Tree := .branch .a treeSlab1RLL treeSlab1RLR
theorem validSlab1RL : check treeSlab1RL ⟨250000000,500000000,500000000,750000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLL,validSlab1RLR⟩

def treeSlab1RRLRLRR : Tree := .branch .b treeSlab1RRLRLRRL treeSlab1RRLRLRRR
theorem validSlab1RRLRLRR : check treeSlab1RRLRLRR ⟨375000000,500000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRLRLRRL,validSlab1RRLRLRRR⟩

def treeSlab1RRLRLR : Tree := .branch .j treeSlab1RRLRLRL treeSlab1RRLRLRR
theorem validSlab1RRLRLR : check treeSlab1RRLRLR ⟨375000000,500000000,750000000,875000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRLRLRL,validSlab1RRLRLRR⟩

def treeSlab1RRLRL : Tree := .branch .a treeSlab1RRLRLL treeSlab1RRLRLR
theorem validSlab1RRLRL : check treeSlab1RRLRL ⟨375000000,500000000,750000000,875000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRLRLL,validSlab1RRLRLR⟩

def treeSlab1RRLR : Tree := .branch .h treeSlab1RRLRL treeSlab1RRLRR
theorem validSlab1RRLR : check treeSlab1RRLR ⟨375000000,500000000,750000000,1000000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRLRL,validSlab1RRLRR⟩

def treeSlab1RRL : Tree := .branch .b treeSlab1RRLL treeSlab1RRLR
theorem validSlab1RRL : check treeSlab1RRL ⟨250000000,500000000,750000000,1000000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRLL,validSlab1RRLR⟩

def treeSlab1RRRLRLLRL : Tree := .branch .h treeSlab1RRRLRLLRLL treeSlab1RRRLRLLRLR
theorem validSlab1RRRLRLLRL : check treeSlab1RRRLRLLRL ⟨375000000,437500000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLLRLL,validSlab1RRRLRLLRLR⟩

def treeSlab1RRRLRLLRRLL : Tree := .branch .j treeSlab1RRRLRLLRRLLL treeSlab1RRRLRLLRRLLR
theorem validSlab1RRRLRLLRRLL : check treeSlab1RRRLRLLRRLL ⟨437500000,500000000,750000000,812500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLLRRLLL,validSlab1RRRLRLLRRLLR⟩

def treeSlab1RRRLRLLRRL : Tree := .branch .a treeSlab1RRRLRLLRRLL treeSlab1RRRLRLLRRLR
theorem validSlab1RRRLRLLRRL : check treeSlab1RRRLRLLRRL ⟨437500000,500000000,750000000,812500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLLRRLL,validSlab1RRRLRLLRRLR⟩

def treeSlab1RRRLRLLRR : Tree := .branch .h treeSlab1RRRLRLLRRL treeSlab1RRRLRLLRRR
theorem validSlab1RRRLRLLRR : check treeSlab1RRRLRLLRR ⟨437500000,500000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLLRRL,validSlab1RRRLRLLRRR⟩

def treeSlab1RRRLRLLR : Tree := .branch .b treeSlab1RRRLRLLRL treeSlab1RRRLRLLRR
theorem validSlab1RRRLRLLR : check treeSlab1RRRLRLLR ⟨375000000,500000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLLRL,validSlab1RRRLRLLRR⟩

def treeSlab1RRRLRLL : Tree := .branch .j treeSlab1RRRLRLLL treeSlab1RRRLRLLR
theorem validSlab1RRRLRLL : check treeSlab1RRRLRLL ⟨375000000,500000000,750000000,875000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLLL,validSlab1RRRLRLLR⟩

def treeSlab1RRRLRL : Tree := .branch .a treeSlab1RRRLRLL treeSlab1RRRLRLR
theorem validSlab1RRRLRL : check treeSlab1RRRLRL ⟨375000000,500000000,750000000,875000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRLL,validSlab1RRRLRLR⟩

def treeSlab1RRRLR : Tree := .branch .h treeSlab1RRRLRL treeSlab1RRRLRR
theorem validSlab1RRRLR : check treeSlab1RRRLR ⟨375000000,500000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLRL,validSlab1RRRLRR⟩

def treeSlab1RRRL : Tree := .branch .b treeSlab1RRRLL treeSlab1RRRLR
theorem validSlab1RRRL : check treeSlab1RRRL ⟨250000000,500000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRLL,validSlab1RRRLR⟩

def treeSlab1RRRR : Tree := .branch .b treeSlab1RRRRL treeSlab1RRRRR
theorem validSlab1RRRR : check treeSlab1RRRR ⟨250000000,500000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRRL,validSlab1RRRRR⟩

def treeSlab1RRR : Tree := .branch .j treeSlab1RRRL treeSlab1RRRR
theorem validSlab1RRR : check treeSlab1RRR ⟨250000000,500000000,750000000,1000000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRL,validSlab1RRRR⟩

def treeSlab1RR : Tree := .branch .a treeSlab1RRL treeSlab1RRR
theorem validSlab1RR : check treeSlab1RR ⟨250000000,500000000,750000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRL,validSlab1RRR⟩

def treeSlab1R : Tree := .branch .h treeSlab1RL treeSlab1RR
theorem validSlab1R : check treeSlab1R ⟨250000000,500000000,500000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RL,validSlab1RR⟩

def treeSlab1 : Tree := .branch .h treeSlab1L treeSlab1R
theorem validSlab1 : check treeSlab1 ⟨250000000,500000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1L,validSlab1R⟩

def treeSlab2LLLLLL : Tree := .branch .a treeSlab2LLLLLLL treeSlab2LLLLLLR
theorem validSlab2LLLLLL : check treeSlab2LLLLLL ⟨500000000,750000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLLLL,validSlab2LLLLLLR⟩

def treeSlab2LLLLLRRL : Tree := .branch .b treeSlab2LLLLLRRLL treeSlab2LLLLLRRLR
theorem validSlab2LLLLLRRL : check treeSlab2LLLLLRRL ⟨500000000,750000000,125000000,250000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLLRRLL,validSlab2LLLLLRRLR⟩

def treeSlab2LLLLLRR : Tree := .branch .j treeSlab2LLLLLRRL treeSlab2LLLLLRRR
theorem validSlab2LLLLLRR : check treeSlab2LLLLLRR ⟨500000000,750000000,125000000,250000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLLRRL,validSlab2LLLLLRRR⟩

def treeSlab2LLLLLR : Tree := .branch .a treeSlab2LLLLLRL treeSlab2LLLLLRR
theorem validSlab2LLLLLR : check treeSlab2LLLLLR ⟨500000000,750000000,125000000,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLLRL,validSlab2LLLLLRR⟩

def treeSlab2LLLLL : Tree := .branch .h treeSlab2LLLLLL treeSlab2LLLLLR
theorem validSlab2LLLLL : check treeSlab2LLLLL ⟨500000000,750000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLLL,validSlab2LLLLLR⟩

def treeSlab2LLLLR : Tree := .branch .h treeSlab2LLLLRL treeSlab2LLLLRR
theorem validSlab2LLLLR : check treeSlab2LLLLR ⟨750000000,1000000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLRL,validSlab2LLLLRR⟩

def treeSlab2LLLL : Tree := .branch .b treeSlab2LLLLL treeSlab2LLLLR
theorem validSlab2LLLL : check treeSlab2LLLL ⟨500000000,1000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLL,validSlab2LLLLR⟩

def treeSlab2LLLRLLLLL : Tree := .branch .b treeSlab2LLLRLLLLLL treeSlab2LLLRLLLLLR
theorem validSlab2LLLRLLLLL : check treeSlab2LLLRLLLLL ⟨500000000,750000000,0,125000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLLLLL,validSlab2LLLRLLLLLR⟩

def treeSlab2LLLRLLLL : Tree := .branch .j treeSlab2LLLRLLLLL treeSlab2LLLRLLLLR
theorem validSlab2LLLRLLLL : check treeSlab2LLLRLLLL ⟨500000000,750000000,0,125000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLLLL,validSlab2LLLRLLLLR⟩

def treeSlab2LLLRLLL : Tree := .branch .a treeSlab2LLLRLLLL treeSlab2LLLRLLLR
theorem validSlab2LLLRLLL : check treeSlab2LLLRLLL ⟨500000000,750000000,0,125000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLLL,validSlab2LLLRLLLR⟩

def treeSlab2LLLRLLRLLL : Tree := .branch .h treeSlab2LLLRLLRLLLL treeSlab2LLLRLLRLLLR
theorem validSlab2LLLRLLRLLL : check treeSlab2LLLRLLRLLL ⟨500000000,625000000,125000000,250000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLLLL,validSlab2LLLRLLRLLLR⟩

def treeSlab2LLLRLLRLLR : Tree := .branch .h treeSlab2LLLRLLRLLRL treeSlab2LLLRLLRLLRR
theorem validSlab2LLLRLLRLLR : check treeSlab2LLLRLLRLLR ⟨625000000,750000000,125000000,250000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLLRL,validSlab2LLLRLLRLLRR⟩

def treeSlab2LLLRLLRLL : Tree := .branch .b treeSlab2LLLRLLRLLL treeSlab2LLLRLLRLLR
theorem validSlab2LLLRLLRLL : check treeSlab2LLLRLLRLL ⟨500000000,750000000,125000000,250000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLLL,validSlab2LLLRLLRLLR⟩

def treeSlab2LLLRLLRLRRR : Tree := .branch .a treeSlab2LLLRLLRLRRRL treeSlab2LLLRLLRLRRRR
theorem validSlab2LLLRLLRLRRR : check treeSlab2LLLRLLRLRRR ⟨625000000,750000000,187500000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLRRRL,validSlab2LLLRLLRLRRRR⟩

def treeSlab2LLLRLLRLRR : Tree := .branch .h treeSlab2LLLRLLRLRRL treeSlab2LLLRLLRLRRR
theorem validSlab2LLLRLLRLRR : check treeSlab2LLLRLLRLRR ⟨625000000,750000000,125000000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLRRL,validSlab2LLLRLLRLRRR⟩

def treeSlab2LLLRLLRLR : Tree := .branch .b treeSlab2LLLRLLRLRL treeSlab2LLLRLLRLRR
theorem validSlab2LLLRLLRLR : check treeSlab2LLLRLLRLR ⟨500000000,750000000,125000000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLRL,validSlab2LLLRLLRLRR⟩

def treeSlab2LLLRLLRL : Tree := .branch .j treeSlab2LLLRLLRLL treeSlab2LLLRLLRLR
theorem validSlab2LLLRLLRL : check treeSlab2LLLRLLRL ⟨500000000,750000000,125000000,250000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLL,validSlab2LLLRLLRLR⟩

def treeSlab2LLLRLLRRLR : Tree := .branch .h treeSlab2LLLRLLRRLRL treeSlab2LLLRLLRRLRR
theorem validSlab2LLLRLLRRLR : check treeSlab2LLLRLLRRLR ⟨625000000,750000000,125000000,250000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRRLRL,validSlab2LLLRLLRRLRR⟩

def treeSlab2LLLRLLRRL : Tree := .branch .b treeSlab2LLLRLLRRLL treeSlab2LLLRLLRRLR
theorem validSlab2LLLRLLRRL : check treeSlab2LLLRLLRRL ⟨500000000,750000000,125000000,250000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRRLL,validSlab2LLLRLLRRLR⟩

def treeSlab2LLLRLLRR : Tree := .branch .j treeSlab2LLLRLLRRL treeSlab2LLLRLLRRR
theorem validSlab2LLLRLLRR : check treeSlab2LLLRLLRR ⟨500000000,750000000,125000000,250000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRRL,validSlab2LLLRLLRRR⟩

def treeSlab2LLLRLLR : Tree := .branch .a treeSlab2LLLRLLRL treeSlab2LLLRLLRR
theorem validSlab2LLLRLLR : check treeSlab2LLLRLLR ⟨500000000,750000000,125000000,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRL,validSlab2LLLRLLRR⟩

def treeSlab2LLLRLL : Tree := .branch .h treeSlab2LLLRLLL treeSlab2LLLRLLR
theorem validSlab2LLLRLL : check treeSlab2LLLRLL ⟨500000000,750000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLL,validSlab2LLLRLLR⟩

def treeSlab2LLLRLRLLR : Tree := .branch .b treeSlab2LLLRLRLLRL treeSlab2LLLRLRLLRR
theorem validSlab2LLLRLRLLR : check treeSlab2LLLRLRLLR ⟨750000000,1000000000,0,125000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRLLRL,validSlab2LLLRLRLLRR⟩

def treeSlab2LLLRLRLL : Tree := .branch .j treeSlab2LLLRLRLLL treeSlab2LLLRLRLLR
theorem validSlab2LLLRLRLL : check treeSlab2LLLRLRLL ⟨750000000,1000000000,0,125000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRLLL,validSlab2LLLRLRLLR⟩

def treeSlab2LLLRLRLRR : Tree := .branch .b treeSlab2LLLRLRLRRL treeSlab2LLLRLRLRRR
theorem validSlab2LLLRLRLRR : check treeSlab2LLLRLRLRR ⟨750000000,1000000000,0,125000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRLRRL,validSlab2LLLRLRLRRR⟩

def treeSlab2LLLRLRLR : Tree := .branch .j treeSlab2LLLRLRLRL treeSlab2LLLRLRLRR
theorem validSlab2LLLRLRLR : check treeSlab2LLLRLRLR ⟨750000000,1000000000,0,125000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRLRL,validSlab2LLLRLRLRR⟩

def treeSlab2LLLRLRL : Tree := .branch .a treeSlab2LLLRLRLL treeSlab2LLLRLRLR
theorem validSlab2LLLRLRL : check treeSlab2LLLRLRL ⟨750000000,1000000000,0,125000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRLL,validSlab2LLLRLRLR⟩

def treeSlab2LLLRLRRLRLL : Tree := .branch .a treeSlab2LLLRLRRLRLLL treeSlab2LLLRLRRLRLLR
theorem validSlab2LLLRLRRLRLL : check treeSlab2LLLRLRRLRLL ⟨750000000,875000000,125000000,187500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRLRLLL,validSlab2LLLRLRRLRLLR⟩

def treeSlab2LLLRLRRLRLR : Tree := .branch .a treeSlab2LLLRLRRLRLRL treeSlab2LLLRLRRLRLRR
theorem validSlab2LLLRLRRLRLR : check treeSlab2LLLRLRRLRLR ⟨750000000,875000000,187500000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRLRLRL,validSlab2LLLRLRRLRLRR⟩

def treeSlab2LLLRLRRLRL : Tree := .branch .h treeSlab2LLLRLRRLRLL treeSlab2LLLRLRRLRLR
theorem validSlab2LLLRLRRLRL : check treeSlab2LLLRLRRLRL ⟨750000000,875000000,125000000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRLRLL,validSlab2LLLRLRRLRLR⟩

def treeSlab2LLLRLRRLR : Tree := .branch .b treeSlab2LLLRLRRLRL treeSlab2LLLRLRRLRR
theorem validSlab2LLLRLRRLR : check treeSlab2LLLRLRRLR ⟨750000000,1000000000,125000000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRLRL,validSlab2LLLRLRRLRR⟩

def treeSlab2LLLRLRRL : Tree := .branch .j treeSlab2LLLRLRRLL treeSlab2LLLRLRRLR
theorem validSlab2LLLRLRRL : check treeSlab2LLLRLRRL ⟨750000000,1000000000,125000000,250000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRLL,validSlab2LLLRLRRLR⟩

def treeSlab2LLLRLRRRRL : Tree := .branch .h treeSlab2LLLRLRRRRLL treeSlab2LLLRLRRRRLR
theorem validSlab2LLLRLRRRRL : check treeSlab2LLLRLRRRRL ⟨750000000,875000000,125000000,250000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRRRLL,validSlab2LLLRLRRRRLR⟩

def treeSlab2LLLRLRRRR : Tree := .branch .b treeSlab2LLLRLRRRRL treeSlab2LLLRLRRRRR
theorem validSlab2LLLRLRRRR : check treeSlab2LLLRLRRRR ⟨750000000,1000000000,125000000,250000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRRRL,validSlab2LLLRLRRRRR⟩

def treeSlab2LLLRLRRR : Tree := .branch .j treeSlab2LLLRLRRRL treeSlab2LLLRLRRRR
theorem validSlab2LLLRLRRR : check treeSlab2LLLRLRRR ⟨750000000,1000000000,125000000,250000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRRL,validSlab2LLLRLRRRR⟩

def treeSlab2LLLRLRR : Tree := .branch .a treeSlab2LLLRLRRL treeSlab2LLLRLRRR
theorem validSlab2LLLRLRR : check treeSlab2LLLRLRR ⟨750000000,1000000000,125000000,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRL,validSlab2LLLRLRRR⟩

def treeSlab2LLLRLR : Tree := .branch .h treeSlab2LLLRLRL treeSlab2LLLRLRR
theorem validSlab2LLLRLR : check treeSlab2LLLRLR ⟨750000000,1000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRL,validSlab2LLLRLRR⟩

def treeSlab2LLLRL : Tree := .branch .b treeSlab2LLLRLL treeSlab2LLLRLR
theorem validSlab2LLLRL : check treeSlab2LLLRL ⟨500000000,1000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLL,validSlab2LLLRLR⟩

def treeSlab2LLLRRRR : Tree := .branch .a treeSlab2LLLRRRRL treeSlab2LLLRRRRR
theorem validSlab2LLLRRRR : check treeSlab2LLLRRRR ⟨750000000,1000000000,125000000,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRRRRL,validSlab2LLLRRRRR⟩

def treeSlab2LLLRRR : Tree := .branch .h treeSlab2LLLRRRL treeSlab2LLLRRRR
theorem validSlab2LLLRRR : check treeSlab2LLLRRR ⟨750000000,1000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRRRL,validSlab2LLLRRRR⟩

def treeSlab2LLLRR : Tree := .branch .b treeSlab2LLLRRL treeSlab2LLLRRR
theorem validSlab2LLLRR : check treeSlab2LLLRR ⟨500000000,1000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRRL,validSlab2LLLRRR⟩

def treeSlab2LLLR : Tree := .branch .j treeSlab2LLLRL treeSlab2LLLRR
theorem validSlab2LLLR : check treeSlab2LLLR ⟨500000000,1000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRL,validSlab2LLLRR⟩

def treeSlab2LLL : Tree := .branch .a treeSlab2LLLL treeSlab2LLLR
theorem validSlab2LLL : check treeSlab2LLL ⟨500000000,1000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLL,validSlab2LLLR⟩

def treeSlab2LLRLLLRLL : Tree := .branch .h treeSlab2LLRLLLRLLL treeSlab2LLRLLLRLLR
theorem validSlab2LLRLLLRLL : check treeSlab2LLRLLLRLL ⟨500000000,625000000,250000000,375000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLRLLL,validSlab2LLRLLLRLLR⟩

def treeSlab2LLRLLLRL : Tree := .branch .b treeSlab2LLRLLLRLL treeSlab2LLRLLLRLR
theorem validSlab2LLRLLLRL : check treeSlab2LLRLLLRL ⟨500000000,750000000,250000000,375000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLRLL,validSlab2LLRLLLRLR⟩

def treeSlab2LLRLLLRRR : Tree := .branch .h treeSlab2LLRLLLRRRL treeSlab2LLRLLLRRRR
theorem validSlab2LLRLLLRRR : check treeSlab2LLRLLLRRR ⟨625000000,750000000,250000000,375000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLRRRL,validSlab2LLRLLLRRRR⟩

def treeSlab2LLRLLLRR : Tree := .branch .b treeSlab2LLRLLLRRL treeSlab2LLRLLLRRR
theorem validSlab2LLRLLLRR : check treeSlab2LLRLLLRR ⟨500000000,750000000,250000000,375000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLRRL,validSlab2LLRLLLRRR⟩

def treeSlab2LLRLLLR : Tree := .branch .j treeSlab2LLRLLLRL treeSlab2LLRLLLRR
theorem validSlab2LLRLLLR : check treeSlab2LLRLLLR ⟨500000000,750000000,250000000,375000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLRL,validSlab2LLRLLLRR⟩

def treeSlab2LLRLLL : Tree := .branch .a treeSlab2LLRLLLL treeSlab2LLRLLLR
theorem validSlab2LLRLLL : check treeSlab2LLRLLL ⟨500000000,750000000,250000000,375000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLL,validSlab2LLRLLLR⟩

def treeSlab2LLRLLRRLL : Tree := .branch .h treeSlab2LLRLLRRLLL treeSlab2LLRLLRRLLR
theorem validSlab2LLRLLRRLL : check treeSlab2LLRLLRRLL ⟨500000000,625000000,375000000,500000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRLLL,validSlab2LLRLLRRLLR⟩

def treeSlab2LLRLLRRL : Tree := .branch .b treeSlab2LLRLLRRLL treeSlab2LLRLLRRLR
theorem validSlab2LLRLLRRL : check treeSlab2LLRLLRRL ⟨500000000,750000000,375000000,500000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRLL,validSlab2LLRLLRRLR⟩

def treeSlab2LLRLLRRRL : Tree := .branch .h treeSlab2LLRLLRRRLL treeSlab2LLRLLRRRLR
theorem validSlab2LLRLLRRRL : check treeSlab2LLRLLRRRL ⟨500000000,625000000,375000000,500000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRLL,validSlab2LLRLLRRRLR⟩

def treeSlab2LLRLLRRRRLR : Tree := .branch .j treeSlab2LLRLLRRRRLRL treeSlab2LLRLLRRRRLRR
theorem validSlab2LLRLLRRRRLR : check treeSlab2LLRLLRRRRLR ⟨625000000,750000000,375000000,437500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRRLRL,validSlab2LLRLLRRRRLRR⟩

def treeSlab2LLRLLRRRRL : Tree := .branch .a treeSlab2LLRLLRRRRLL treeSlab2LLRLLRRRRLR
theorem validSlab2LLRLLRRRRL : check treeSlab2LLRLLRRRRL ⟨625000000,750000000,375000000,437500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRRLL,validSlab2LLRLLRRRRLR⟩

def treeSlab2LLRLLRRRRRR : Tree := .branch .j treeSlab2LLRLLRRRRRRL treeSlab2LLRLLRRRRRRR
theorem validSlab2LLRLLRRRRRR : check treeSlab2LLRLLRRRRRR ⟨625000000,750000000,437500000,500000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRRRRL,validSlab2LLRLLRRRRRRR⟩

def treeSlab2LLRLLRRRRR : Tree := .branch .a treeSlab2LLRLLRRRRRL treeSlab2LLRLLRRRRRR
theorem validSlab2LLRLLRRRRR : check treeSlab2LLRLLRRRRR ⟨625000000,750000000,437500000,500000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRRRL,validSlab2LLRLLRRRRRR⟩

def treeSlab2LLRLLRRRR : Tree := .branch .h treeSlab2LLRLLRRRRL treeSlab2LLRLLRRRRR
theorem validSlab2LLRLLRRRR : check treeSlab2LLRLLRRRR ⟨625000000,750000000,375000000,500000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRRL,validSlab2LLRLLRRRRR⟩

def treeSlab2LLRLLRRR : Tree := .branch .b treeSlab2LLRLLRRRL treeSlab2LLRLLRRRR
theorem validSlab2LLRLLRRR : check treeSlab2LLRLLRRR ⟨500000000,750000000,375000000,500000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRL,validSlab2LLRLLRRRR⟩

def treeSlab2LLRLLRR : Tree := .branch .j treeSlab2LLRLLRRL treeSlab2LLRLLRRR
theorem validSlab2LLRLLRR : check treeSlab2LLRLLRR ⟨500000000,750000000,375000000,500000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRL,validSlab2LLRLLRRR⟩

def treeSlab2LLRLLR : Tree := .branch .a treeSlab2LLRLLRL treeSlab2LLRLLRR
theorem validSlab2LLRLLR : check treeSlab2LLRLLR ⟨500000000,750000000,375000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRL,validSlab2LLRLLRR⟩

def treeSlab2LLRLL : Tree := .branch .h treeSlab2LLRLLL treeSlab2LLRLLR
theorem validSlab2LLRLL : check treeSlab2LLRLL ⟨500000000,750000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLL,validSlab2LLRLLR⟩

def treeSlab2LLRLR : Tree := .branch .h treeSlab2LLRLRL treeSlab2LLRLRR
theorem validSlab2LLRLR : check treeSlab2LLRLR ⟨750000000,1000000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLRL,validSlab2LLRLRR⟩

def treeSlab2LLRL : Tree := .branch .b treeSlab2LLRLL treeSlab2LLRLR
theorem validSlab2LLRL : check treeSlab2LLRL ⟨500000000,1000000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLL,validSlab2LLRLR⟩

def treeSlab2LLRRLLLLLLL : Tree := .branch .a treeSlab2LLRRLLLLLLLL treeSlab2LLRRLLLLLLLR
theorem validSlab2LLRRLLLLLLL : check treeSlab2LLRRLLLLLLL ⟨500000000,625000000,250000000,312500000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLLLLL,validSlab2LLRRLLLLLLLR⟩

def treeSlab2LLRRLLLLLLR : Tree := .branch .a treeSlab2LLRRLLLLLLRL treeSlab2LLRRLLLLLLRR
theorem validSlab2LLRRLLLLLLR : check treeSlab2LLRRLLLLLLR ⟨500000000,625000000,312500000,375000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLLLRL,validSlab2LLRRLLLLLLRR⟩

def treeSlab2LLRRLLLLLL : Tree := .branch .h treeSlab2LLRRLLLLLLL treeSlab2LLRRLLLLLLR
theorem validSlab2LLRRLLLLLL : check treeSlab2LLRRLLLLLL ⟨500000000,625000000,250000000,375000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLLLL,validSlab2LLRRLLLLLLR⟩

def treeSlab2LLRRLLLLLR : Tree := .branch .h treeSlab2LLRRLLLLLRL treeSlab2LLRRLLLLLRR
theorem validSlab2LLRRLLLLLR : check treeSlab2LLRRLLLLLR ⟨625000000,750000000,250000000,375000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLLRL,validSlab2LLRRLLLLLRR⟩

def treeSlab2LLRRLLLLL : Tree := .branch .b treeSlab2LLRRLLLLLL treeSlab2LLRRLLLLLR
theorem validSlab2LLRRLLLLL : check treeSlab2LLRRLLLLL ⟨500000000,750000000,250000000,375000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLLL,validSlab2LLRRLLLLLR⟩

def treeSlab2LLRRLLLLRLR : Tree := .branch .a treeSlab2LLRRLLLLRLRL treeSlab2LLRRLLLLRLRR
theorem validSlab2LLRRLLLLRLR : check treeSlab2LLRRLLLLRLR ⟨500000000,625000000,312500000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRLRL,validSlab2LLRRLLLLRLRR⟩

def treeSlab2LLRRLLLLRL : Tree := .branch .h treeSlab2LLRRLLLLRLL treeSlab2LLRRLLLLRLR
theorem validSlab2LLRRLLLLRL : check treeSlab2LLRRLLLLRL ⟨500000000,625000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRLL,validSlab2LLRRLLLLRLR⟩

def treeSlab2LLRRLLLLRRLL : Tree := .branch .j treeSlab2LLRRLLLLRRLLL treeSlab2LLRRLLLLRRLLR
theorem validSlab2LLRRLLLLRRLL : check treeSlab2LLRRLLLLRRLL ⟨625000000,750000000,250000000,312500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRLLL,validSlab2LLRRLLLLRRLLR⟩

def treeSlab2LLRRLLLLRRLR : Tree := .branch .j treeSlab2LLRRLLLLRRLRL treeSlab2LLRRLLLLRRLRR
theorem validSlab2LLRRLLLLRRLR : check treeSlab2LLRRLLLLRRLR ⟨625000000,750000000,250000000,312500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRLRL,validSlab2LLRRLLLLRRLRR⟩

def treeSlab2LLRRLLLLRRL : Tree := .branch .a treeSlab2LLRRLLLLRRLL treeSlab2LLRRLLLLRRLR
theorem validSlab2LLRRLLLLRRL : check treeSlab2LLRRLLLLRRL ⟨625000000,750000000,250000000,312500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRLL,validSlab2LLRRLLLLRRLR⟩

def treeSlab2LLRRLLLLRRRL : Tree := .branch .j treeSlab2LLRRLLLLRRRLL treeSlab2LLRRLLLLRRRLR
theorem validSlab2LLRRLLLLRRRL : check treeSlab2LLRRLLLLRRRL ⟨625000000,750000000,312500000,375000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRRLL,validSlab2LLRRLLLLRRRLR⟩

def treeSlab2LLRRLLLLRRRRL : Tree := .branch .b treeSlab2LLRRLLLLRRRRLL treeSlab2LLRRLLLLRRRRLR
theorem validSlab2LLRRLLLLRRRRL : check treeSlab2LLRRLLLLRRRRL ⟨625000000,750000000,312500000,375000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRRRLL,validSlab2LLRRLLLLRRRRLR⟩

def treeSlab2LLRRLLLLRRRR : Tree := .branch .j treeSlab2LLRRLLLLRRRRL treeSlab2LLRRLLLLRRRRR
theorem validSlab2LLRRLLLLRRRR : check treeSlab2LLRRLLLLRRRR ⟨625000000,750000000,312500000,375000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRRRL,validSlab2LLRRLLLLRRRRR⟩

def treeSlab2LLRRLLLLRRR : Tree := .branch .a treeSlab2LLRRLLLLRRRL treeSlab2LLRRLLLLRRRR
theorem validSlab2LLRRLLLLRRR : check treeSlab2LLRRLLLLRRR ⟨625000000,750000000,312500000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRRL,validSlab2LLRRLLLLRRRR⟩

def treeSlab2LLRRLLLLRR : Tree := .branch .h treeSlab2LLRRLLLLRRL treeSlab2LLRRLLLLRRR
theorem validSlab2LLRRLLLLRR : check treeSlab2LLRRLLLLRR ⟨625000000,750000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRL,validSlab2LLRRLLLLRRR⟩

def treeSlab2LLRRLLLLR : Tree := .branch .b treeSlab2LLRRLLLLRL treeSlab2LLRRLLLLRR
theorem validSlab2LLRRLLLLR : check treeSlab2LLRRLLLLR ⟨500000000,750000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRL,validSlab2LLRRLLLLRR⟩

def treeSlab2LLRRLLLL : Tree := .branch .j treeSlab2LLRRLLLLL treeSlab2LLRRLLLLR
theorem validSlab2LLRRLLLL : check treeSlab2LLRRLLLL ⟨500000000,750000000,250000000,375000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLL,validSlab2LLRRLLLLR⟩

def treeSlab2LLRRLLLRLL : Tree := .branch .h treeSlab2LLRRLLLRLLL treeSlab2LLRRLLLRLLR
theorem validSlab2LLRRLLLRLL : check treeSlab2LLRRLLLRLL ⟨500000000,625000000,250000000,375000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRLLL,validSlab2LLRRLLLRLLR⟩

def treeSlab2LLRRLLLRL : Tree := .branch .b treeSlab2LLRRLLLRLL treeSlab2LLRRLLLRLR
theorem validSlab2LLRRLLLRL : check treeSlab2LLRRLLLRL ⟨500000000,750000000,250000000,375000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRLL,validSlab2LLRRLLLRLR⟩

def treeSlab2LLRRLLLRRRR : Tree := .branch .a treeSlab2LLRRLLLRRRRL treeSlab2LLRRLLLRRRRR
theorem validSlab2LLRRLLLRRRR : check treeSlab2LLRRLLLRRRR ⟨625000000,750000000,312500000,375000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRRRRL,validSlab2LLRRLLLRRRRR⟩

def treeSlab2LLRRLLLRRR : Tree := .branch .h treeSlab2LLRRLLLRRRL treeSlab2LLRRLLLRRRR
theorem validSlab2LLRRLLLRRR : check treeSlab2LLRRLLLRRR ⟨625000000,750000000,250000000,375000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRRRL,validSlab2LLRRLLLRRRR⟩

def treeSlab2LLRRLLLRR : Tree := .branch .b treeSlab2LLRRLLLRRL treeSlab2LLRRLLLRRR
theorem validSlab2LLRRLLLRR : check treeSlab2LLRRLLLRR ⟨500000000,750000000,250000000,375000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRRL,validSlab2LLRRLLLRRR⟩

def treeSlab2LLRRLLLR : Tree := .branch .j treeSlab2LLRRLLLRL treeSlab2LLRRLLLRR
theorem validSlab2LLRRLLLR : check treeSlab2LLRRLLLR ⟨500000000,750000000,250000000,375000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRL,validSlab2LLRRLLLRR⟩

def treeSlab2LLRRLLL : Tree := .branch .a treeSlab2LLRRLLLL treeSlab2LLRRLLLR
theorem validSlab2LLRRLLL : check treeSlab2LLRRLLL ⟨500000000,750000000,250000000,375000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLL,validSlab2LLRRLLLR⟩

def treeSlab2LLRRLLRLLLL : Tree := .branch .a treeSlab2LLRRLLRLLLLL treeSlab2LLRRLLRLLLLR
theorem validSlab2LLRRLLRLLLL : check treeSlab2LLRRLLRLLLL ⟨500000000,625000000,375000000,437500000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLLLLL,validSlab2LLRRLLRLLLLR⟩

def treeSlab2LLRRLLRLLLR : Tree := .branch .a treeSlab2LLRRLLRLLLRL treeSlab2LLRRLLRLLLRR
theorem validSlab2LLRRLLRLLLR : check treeSlab2LLRRLLRLLLR ⟨500000000,625000000,437500000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLLLRL,validSlab2LLRRLLRLLLRR⟩

def treeSlab2LLRRLLRLLL : Tree := .branch .h treeSlab2LLRRLLRLLLL treeSlab2LLRRLLRLLLR
theorem validSlab2LLRRLLRLLL : check treeSlab2LLRRLLRLLL ⟨500000000,625000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLLLL,validSlab2LLRRLLRLLLR⟩

def treeSlab2LLRRLLRLL : Tree := .branch .b treeSlab2LLRRLLRLLL treeSlab2LLRRLLRLLR
theorem validSlab2LLRRLLRLL : check treeSlab2LLRRLLRLL ⟨500000000,750000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLLL,validSlab2LLRRLLRLLR⟩

def treeSlab2LLRRLLRLRLLR : Tree := .branch .j treeSlab2LLRRLLRLRLLRL treeSlab2LLRRLLRLRLLRR
theorem validSlab2LLRRLLRLRLLR : check treeSlab2LLRRLLRLRLLR ⟨500000000,625000000,375000000,437500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLLRL,validSlab2LLRRLLRLRLLRR⟩

def treeSlab2LLRRLLRLRLL : Tree := .branch .a treeSlab2LLRRLLRLRLLL treeSlab2LLRRLLRLRLLR
theorem validSlab2LLRRLLRLRLL : check treeSlab2LLRRLLRLRLL ⟨500000000,625000000,375000000,437500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLLL,validSlab2LLRRLLRLRLLR⟩

def treeSlab2LLRRLLRLRLRLL : Tree := .branch .b treeSlab2LLRRLLRLRLRLLL treeSlab2LLRRLLRLRLRLLR
theorem validSlab2LLRRLLRLRLRLL : check treeSlab2LLRRLLRLRLRLL ⟨500000000,625000000,437500000,500000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLRLLL,validSlab2LLRRLLRLRLRLLR⟩

def treeSlab2LLRRLLRLRLRL : Tree := .branch .j treeSlab2LLRRLLRLRLRLL treeSlab2LLRRLLRLRLRLR
theorem validSlab2LLRRLLRLRLRL : check treeSlab2LLRRLLRLRLRL ⟨500000000,625000000,437500000,500000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLRLL,validSlab2LLRRLLRLRLRLR⟩

def treeSlab2LLRRLLRLRLRRL : Tree := .branch .b treeSlab2LLRRLLRLRLRRLL treeSlab2LLRRLLRLRLRRLR
theorem validSlab2LLRRLLRLRLRRL : check treeSlab2LLRRLLRLRLRRL ⟨500000000,625000000,437500000,500000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLRRLL,validSlab2LLRRLLRLRLRRLR⟩

def treeSlab2LLRRLLRLRLRR : Tree := .branch .j treeSlab2LLRRLLRLRLRRL treeSlab2LLRRLLRLRLRRR
theorem validSlab2LLRRLLRLRLRR : check treeSlab2LLRRLLRLRLRR ⟨500000000,625000000,437500000,500000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLRRL,validSlab2LLRRLLRLRLRRR⟩

def treeSlab2LLRRLLRLRLR : Tree := .branch .a treeSlab2LLRRLLRLRLRL treeSlab2LLRRLLRLRLRR
theorem validSlab2LLRRLLRLRLR : check treeSlab2LLRRLLRLRLR ⟨500000000,625000000,437500000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLRL,validSlab2LLRRLLRLRLRR⟩

def treeSlab2LLRRLLRLRL : Tree := .branch .h treeSlab2LLRRLLRLRLL treeSlab2LLRRLLRLRLR
theorem validSlab2LLRRLLRLRL : check treeSlab2LLRRLLRLRL ⟨500000000,625000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLL,validSlab2LLRRLLRLRLR⟩

def treeSlab2LLRRLLRLRRLLL : Tree := .branch .b treeSlab2LLRRLLRLRRLLLL treeSlab2LLRRLLRLRRLLLR
theorem validSlab2LLRRLLRLRRLLL : check treeSlab2LLRRLLRLRRLLL ⟨625000000,750000000,375000000,437500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRLLLL,validSlab2LLRRLLRLRRLLLR⟩

def treeSlab2LLRRLLRLRRLL : Tree := .branch .j treeSlab2LLRRLLRLRRLLL treeSlab2LLRRLLRLRRLLR
theorem validSlab2LLRRLLRLRRLL : check treeSlab2LLRRLLRLRRLL ⟨625000000,750000000,375000000,437500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRLLL,validSlab2LLRRLLRLRRLLR⟩

def treeSlab2LLRRLLRLRRLR : Tree := .branch .j treeSlab2LLRRLLRLRRLRL treeSlab2LLRRLLRLRRLRR
theorem validSlab2LLRRLLRLRRLR : check treeSlab2LLRRLLRLRRLR ⟨625000000,750000000,375000000,437500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRLRL,validSlab2LLRRLLRLRRLRR⟩

def treeSlab2LLRRLLRLRRL : Tree := .branch .a treeSlab2LLRRLLRLRRLL treeSlab2LLRRLLRLRRLR
theorem validSlab2LLRRLLRLRRL : check treeSlab2LLRRLLRLRRL ⟨625000000,750000000,375000000,437500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRLL,validSlab2LLRRLLRLRRLR⟩

def treeSlab2LLRRLLRLRRRLL : Tree := .branch .b treeSlab2LLRRLLRLRRRLLL treeSlab2LLRRLLRLRRRLLR
theorem validSlab2LLRRLLRLRRRLL : check treeSlab2LLRRLLRLRRRLL ⟨625000000,750000000,437500000,500000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRLLL,validSlab2LLRRLLRLRRRLLR⟩

def treeSlab2LLRRLLRLRRRLR : Tree := .branch .b treeSlab2LLRRLLRLRRRLRL treeSlab2LLRRLLRLRRRLRR
theorem validSlab2LLRRLLRLRRRLR : check treeSlab2LLRRLLRLRRRLR ⟨625000000,750000000,437500000,500000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRLRL,validSlab2LLRRLLRLRRRLRR⟩

def treeSlab2LLRRLLRLRRRL : Tree := .branch .j treeSlab2LLRRLLRLRRRLL treeSlab2LLRRLLRLRRRLR
theorem validSlab2LLRRLLRLRRRL : check treeSlab2LLRRLLRLRRRL ⟨625000000,750000000,437500000,500000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRLL,validSlab2LLRRLLRLRRRLR⟩

def treeSlab2LLRRLLRLRRRRR : Tree := .branch .b treeSlab2LLRRLLRLRRRRRL treeSlab2LLRRLLRLRRRRRR
theorem validSlab2LLRRLLRLRRRRR : check treeSlab2LLRRLLRLRRRRR ⟨625000000,750000000,437500000,500000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRRRL,validSlab2LLRRLLRLRRRRRR⟩

def treeSlab2LLRRLLRLRRRR : Tree := .branch .j treeSlab2LLRRLLRLRRRRL treeSlab2LLRRLLRLRRRRR
theorem validSlab2LLRRLLRLRRRR : check treeSlab2LLRRLLRLRRRR ⟨625000000,750000000,437500000,500000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRRL,validSlab2LLRRLLRLRRRRR⟩

def treeSlab2LLRRLLRLRRR : Tree := .branch .a treeSlab2LLRRLLRLRRRL treeSlab2LLRRLLRLRRRR
theorem validSlab2LLRRLLRLRRR : check treeSlab2LLRRLLRLRRR ⟨625000000,750000000,437500000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRL,validSlab2LLRRLLRLRRRR⟩

def treeSlab2LLRRLLRLRR : Tree := .branch .h treeSlab2LLRRLLRLRRL treeSlab2LLRRLLRLRRR
theorem validSlab2LLRRLLRLRR : check treeSlab2LLRRLLRLRR ⟨625000000,750000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRL,validSlab2LLRRLLRLRRR⟩

def treeSlab2LLRRLLRLR : Tree := .branch .b treeSlab2LLRRLLRLRL treeSlab2LLRRLLRLRR
theorem validSlab2LLRRLLRLR : check treeSlab2LLRRLLRLR ⟨500000000,750000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRL,validSlab2LLRRLLRLRR⟩

def treeSlab2LLRRLLRL : Tree := .branch .j treeSlab2LLRRLLRLL treeSlab2LLRRLLRLR
theorem validSlab2LLRRLLRL : check treeSlab2LLRRLLRL ⟨500000000,750000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLL,validSlab2LLRRLLRLR⟩

def treeSlab2LLRRLLRRLLL : Tree := .branch .a treeSlab2LLRRLLRRLLLL treeSlab2LLRRLLRRLLLR
theorem validSlab2LLRRLLRRLLL : check treeSlab2LLRRLLRRLLL ⟨500000000,625000000,375000000,437500000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRLLLL,validSlab2LLRRLLRRLLLR⟩

def treeSlab2LLRRLLRRLLR : Tree := .branch .a treeSlab2LLRRLLRRLLRL treeSlab2LLRRLLRRLLRR
theorem validSlab2LLRRLLRRLLR : check treeSlab2LLRRLLRRLLR ⟨500000000,625000000,437500000,500000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRLLRL,validSlab2LLRRLLRRLLRR⟩

def treeSlab2LLRRLLRRLL : Tree := .branch .h treeSlab2LLRRLLRRLLL treeSlab2LLRRLLRRLLR
theorem validSlab2LLRRLLRRLL : check treeSlab2LLRRLLRRLL ⟨500000000,625000000,375000000,500000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRLLL,validSlab2LLRRLLRRLLR⟩

def treeSlab2LLRRLLRRL : Tree := .branch .b treeSlab2LLRRLLRRLL treeSlab2LLRRLLRRLR
theorem validSlab2LLRRLLRRL : check treeSlab2LLRRLLRRL ⟨500000000,750000000,375000000,500000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRLL,validSlab2LLRRLLRRLR⟩

def treeSlab2LLRRLLRRRLRLL : Tree := .branch .b treeSlab2LLRRLLRRRLRLLL treeSlab2LLRRLLRRRLRLLR
theorem validSlab2LLRRLLRRRLRLL : check treeSlab2LLRRLLRRRLRLL ⟨500000000,625000000,437500000,500000000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRLRLLL,validSlab2LLRRLLRRRLRLLR⟩

def treeSlab2LLRRLLRRRLRL : Tree := .branch .j treeSlab2LLRRLLRRRLRLL treeSlab2LLRRLLRRRLRLR
theorem validSlab2LLRRLLRRRLRL : check treeSlab2LLRRLLRRRLRL ⟨500000000,625000000,437500000,500000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRLRLL,validSlab2LLRRLLRRRLRLR⟩

def treeSlab2LLRRLLRRRLR : Tree := .branch .a treeSlab2LLRRLLRRRLRL treeSlab2LLRRLLRRRLRR
theorem validSlab2LLRRLLRRRLR : check treeSlab2LLRRLLRRRLR ⟨500000000,625000000,437500000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRLRL,validSlab2LLRRLLRRRLRR⟩

def treeSlab2LLRRLLRRRL : Tree := .branch .h treeSlab2LLRRLLRRRLL treeSlab2LLRRLLRRRLR
theorem validSlab2LLRRLLRRRL : check treeSlab2LLRRLLRRRL ⟨500000000,625000000,375000000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRLL,validSlab2LLRRLLRRRLR⟩

def treeSlab2LLRRLLRRRRLL : Tree := .branch .j treeSlab2LLRRLLRRRRLLL treeSlab2LLRRLLRRRRLLR
theorem validSlab2LLRRLLRRRRLL : check treeSlab2LLRRLLRRRRLL ⟨625000000,750000000,375000000,437500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRRLLL,validSlab2LLRRLLRRRRLLR⟩

def treeSlab2LLRRLLRRRRL : Tree := .branch .a treeSlab2LLRRLLRRRRLL treeSlab2LLRRLLRRRRLR
theorem validSlab2LLRRLLRRRRL : check treeSlab2LLRRLLRRRRL ⟨625000000,750000000,375000000,437500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRRLL,validSlab2LLRRLLRRRRLR⟩

def treeSlab2LLRRLLRRRRRL : Tree := .branch .j treeSlab2LLRRLLRRRRRLL treeSlab2LLRRLLRRRRRLR
theorem validSlab2LLRRLLRRRRRL : check treeSlab2LLRRLLRRRRRL ⟨625000000,750000000,437500000,500000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRRRLL,validSlab2LLRRLLRRRRRLR⟩

def treeSlab2LLRRLLRRRRR : Tree := .branch .a treeSlab2LLRRLLRRRRRL treeSlab2LLRRLLRRRRRR
theorem validSlab2LLRRLLRRRRR : check treeSlab2LLRRLLRRRRR ⟨625000000,750000000,437500000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRRRL,validSlab2LLRRLLRRRRRR⟩

def treeSlab2LLRRLLRRRR : Tree := .branch .h treeSlab2LLRRLLRRRRL treeSlab2LLRRLLRRRRR
theorem validSlab2LLRRLLRRRR : check treeSlab2LLRRLLRRRR ⟨625000000,750000000,375000000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRRL,validSlab2LLRRLLRRRRR⟩

def treeSlab2LLRRLLRRR : Tree := .branch .b treeSlab2LLRRLLRRRL treeSlab2LLRRLLRRRR
theorem validSlab2LLRRLLRRR : check treeSlab2LLRRLLRRR ⟨500000000,750000000,375000000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRL,validSlab2LLRRLLRRRR⟩

def treeSlab2LLRRLLRR : Tree := .branch .j treeSlab2LLRRLLRRL treeSlab2LLRRLLRRR
theorem validSlab2LLRRLLRR : check treeSlab2LLRRLLRR ⟨500000000,750000000,375000000,500000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRL,validSlab2LLRRLLRRR⟩

def treeSlab2LLRRLLR : Tree := .branch .a treeSlab2LLRRLLRL treeSlab2LLRRLLRR
theorem validSlab2LLRRLLR : check treeSlab2LLRRLLR ⟨500000000,750000000,375000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRL,validSlab2LLRRLLRR⟩

def treeSlab2LLRRLL : Tree := .branch .h treeSlab2LLRRLLL treeSlab2LLRRLLR
theorem validSlab2LLRRLL : check treeSlab2LLRRLL ⟨500000000,750000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLL,validSlab2LLRRLLR⟩

def treeSlab2LLRRLRLLRLL : Tree := .branch .a treeSlab2LLRRLRLLRLLL treeSlab2LLRRLRLLRLLR
theorem validSlab2LLRRLRLLRLL : check treeSlab2LLRRLRLLRLL ⟨750000000,875000000,250000000,312500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLRLLL,validSlab2LLRRLRLLRLLR⟩

def treeSlab2LLRRLRLLRLR : Tree := .branch .a treeSlab2LLRRLRLLRLRL treeSlab2LLRRLRLLRLRR
theorem validSlab2LLRRLRLLRLR : check treeSlab2LLRRLRLLRLR ⟨750000000,875000000,312500000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLRLRL,validSlab2LLRRLRLLRLRR⟩

def treeSlab2LLRRLRLLRL : Tree := .branch .h treeSlab2LLRRLRLLRLL treeSlab2LLRRLRLLRLR
theorem validSlab2LLRRLRLLRL : check treeSlab2LLRRLRLLRL ⟨750000000,875000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLRLL,validSlab2LLRRLRLLRLR⟩

def treeSlab2LLRRLRLLR : Tree := .branch .b treeSlab2LLRRLRLLRL treeSlab2LLRRLRLLRR
theorem validSlab2LLRRLRLLR : check treeSlab2LLRRLRLLR ⟨750000000,1000000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLRL,validSlab2LLRRLRLLRR⟩

def treeSlab2LLRRLRLL : Tree := .branch .j treeSlab2LLRRLRLLL treeSlab2LLRRLRLLR
theorem validSlab2LLRRLRLL : check treeSlab2LLRRLRLL ⟨750000000,1000000000,250000000,375000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLL,validSlab2LLRRLRLLR⟩

def treeSlab2LLRRLRLRRL : Tree := .branch .h treeSlab2LLRRLRLRRLL treeSlab2LLRRLRLRRLR
theorem validSlab2LLRRLRLRRL : check treeSlab2LLRRLRLRRL ⟨750000000,875000000,250000000,375000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLRRLL,validSlab2LLRRLRLRRLR⟩

def treeSlab2LLRRLRLRR : Tree := .branch .b treeSlab2LLRRLRLRRL treeSlab2LLRRLRLRRR
theorem validSlab2LLRRLRLRR : check treeSlab2LLRRLRLRR ⟨750000000,1000000000,250000000,375000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLRRL,validSlab2LLRRLRLRRR⟩

def treeSlab2LLRRLRLR : Tree := .branch .j treeSlab2LLRRLRLRL treeSlab2LLRRLRLRR
theorem validSlab2LLRRLRLR : check treeSlab2LLRRLRLR ⟨750000000,1000000000,250000000,375000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLRL,validSlab2LLRRLRLRR⟩

def treeSlab2LLRRLRL : Tree := .branch .a treeSlab2LLRRLRLL treeSlab2LLRRLRLR
theorem validSlab2LLRRLRL : check treeSlab2LLRRLRL ⟨750000000,1000000000,250000000,375000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLL,validSlab2LLRRLRLR⟩

def treeSlab2LLRRLRRLRLL : Tree := .branch .a treeSlab2LLRRLRRLRLLL treeSlab2LLRRLRRLRLLR
theorem validSlab2LLRRLRRLRLL : check treeSlab2LLRRLRRLRLL ⟨750000000,875000000,375000000,437500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLRLLL,validSlab2LLRRLRRLRLLR⟩

def treeSlab2LLRRLRRLRLR : Tree := .branch .a treeSlab2LLRRLRRLRLRL treeSlab2LLRRLRRLRLRR
theorem validSlab2LLRRLRRLRLR : check treeSlab2LLRRLRRLRLR ⟨750000000,875000000,437500000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLRLRL,validSlab2LLRRLRRLRLRR⟩

def treeSlab2LLRRLRRLRL : Tree := .branch .h treeSlab2LLRRLRRLRLL treeSlab2LLRRLRRLRLR
theorem validSlab2LLRRLRRLRL : check treeSlab2LLRRLRRLRL ⟨750000000,875000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLRLL,validSlab2LLRRLRRLRLR⟩

def treeSlab2LLRRLRRLR : Tree := .branch .b treeSlab2LLRRLRRLRL treeSlab2LLRRLRRLRR
theorem validSlab2LLRRLRRLR : check treeSlab2LLRRLRRLR ⟨750000000,1000000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLRL,validSlab2LLRRLRRLRR⟩

def treeSlab2LLRRLRRL : Tree := .branch .j treeSlab2LLRRLRRLL treeSlab2LLRRLRRLR
theorem validSlab2LLRRLRRL : check treeSlab2LLRRLRRL ⟨750000000,1000000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLL,validSlab2LLRRLRRLR⟩

def treeSlab2LLRRLRRRRL : Tree := .branch .h treeSlab2LLRRLRRRRLL treeSlab2LLRRLRRRRLR
theorem validSlab2LLRRLRRRRL : check treeSlab2LLRRLRRRRL ⟨750000000,875000000,375000000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRRRLL,validSlab2LLRRLRRRRLR⟩

def treeSlab2LLRRLRRRR : Tree := .branch .b treeSlab2LLRRLRRRRL treeSlab2LLRRLRRRRR
theorem validSlab2LLRRLRRRR : check treeSlab2LLRRLRRRR ⟨750000000,1000000000,375000000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRRRL,validSlab2LLRRLRRRRR⟩

def treeSlab2LLRRLRRR : Tree := .branch .j treeSlab2LLRRLRRRL treeSlab2LLRRLRRRR
theorem validSlab2LLRRLRRR : check treeSlab2LLRRLRRR ⟨750000000,1000000000,375000000,500000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRRL,validSlab2LLRRLRRRR⟩

def treeSlab2LLRRLRR : Tree := .branch .a treeSlab2LLRRLRRL treeSlab2LLRRLRRR
theorem validSlab2LLRRLRR : check treeSlab2LLRRLRR ⟨750000000,1000000000,375000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRL,validSlab2LLRRLRRR⟩

def treeSlab2LLRRLR : Tree := .branch .h treeSlab2LLRRLRL treeSlab2LLRRLRR
theorem validSlab2LLRRLR : check treeSlab2LLRRLR ⟨750000000,1000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRL,validSlab2LLRRLRR⟩

def treeSlab2LLRRL : Tree := .branch .b treeSlab2LLRRLL treeSlab2LLRRLR
theorem validSlab2LLRRL : check treeSlab2LLRRL ⟨500000000,1000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLL,validSlab2LLRRLR⟩

def treeSlab2LLRRRLR : Tree := .branch .a treeSlab2LLRRRLRL treeSlab2LLRRRLRR
theorem validSlab2LLRRRLR : check treeSlab2LLRRRLR ⟨500000000,750000000,375000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRLRL,validSlab2LLRRRLRR⟩

def treeSlab2LLRRRL : Tree := .branch .h treeSlab2LLRRRLL treeSlab2LLRRRLR
theorem validSlab2LLRRRL : check treeSlab2LLRRRL ⟨500000000,750000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRLL,validSlab2LLRRRLR⟩

def treeSlab2LLRRRRLLL : Tree := .branch .h treeSlab2LLRRRRLLLL treeSlab2LLRRRRLLLR
theorem validSlab2LLRRRRLLL : check treeSlab2LLRRRRLLL ⟨750000000,875000000,250000000,375000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRLLLL,validSlab2LLRRRRLLLR⟩

def treeSlab2LLRRRRLL : Tree := .branch .b treeSlab2LLRRRRLLL treeSlab2LLRRRRLLR
theorem validSlab2LLRRRRLL : check treeSlab2LLRRRRLL ⟨750000000,1000000000,250000000,375000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRLLL,validSlab2LLRRRRLLR⟩

def treeSlab2LLRRRRLRL : Tree := .branch .b treeSlab2LLRRRRLRLL treeSlab2LLRRRRLRLR
theorem validSlab2LLRRRRLRL : check treeSlab2LLRRRRLRL ⟨750000000,1000000000,250000000,375000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRLRLL,validSlab2LLRRRRLRLR⟩

def treeSlab2LLRRRRLR : Tree := .branch .j treeSlab2LLRRRRLRL treeSlab2LLRRRRLRR
theorem validSlab2LLRRRRLR : check treeSlab2LLRRRRLR ⟨750000000,1000000000,250000000,375000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRLRL,validSlab2LLRRRRLRR⟩

def treeSlab2LLRRRRL : Tree := .branch .a treeSlab2LLRRRRLL treeSlab2LLRRRRLR
theorem validSlab2LLRRRRL : check treeSlab2LLRRRRL ⟨750000000,1000000000,250000000,375000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRLL,validSlab2LLRRRRLR⟩

def treeSlab2LLRRRRRLLR : Tree := .branch .a treeSlab2LLRRRRRLLRL treeSlab2LLRRRRRLLRR
theorem validSlab2LLRRRRRLLR : check treeSlab2LLRRRRRLLR ⟨750000000,875000000,437500000,500000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRRLLRL,validSlab2LLRRRRRLLRR⟩

def treeSlab2LLRRRRRLL : Tree := .branch .h treeSlab2LLRRRRRLLL treeSlab2LLRRRRRLLR
theorem validSlab2LLRRRRRLL : check treeSlab2LLRRRRRLL ⟨750000000,875000000,375000000,500000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRRLLL,validSlab2LLRRRRRLLR⟩

def treeSlab2LLRRRRRL : Tree := .branch .b treeSlab2LLRRRRRLL treeSlab2LLRRRRRLR
theorem validSlab2LLRRRRRL : check treeSlab2LLRRRRRL ⟨750000000,1000000000,375000000,500000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRRLL,validSlab2LLRRRRRLR⟩

def treeSlab2LLRRRRRRL : Tree := .branch .b treeSlab2LLRRRRRRLL treeSlab2LLRRRRRRLR
theorem validSlab2LLRRRRRRL : check treeSlab2LLRRRRRRL ⟨750000000,1000000000,375000000,500000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRRRLL,validSlab2LLRRRRRRLR⟩

def treeSlab2LLRRRRRR : Tree := .branch .j treeSlab2LLRRRRRRL treeSlab2LLRRRRRRR
theorem validSlab2LLRRRRRR : check treeSlab2LLRRRRRR ⟨750000000,1000000000,375000000,500000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRRRL,validSlab2LLRRRRRRR⟩

def treeSlab2LLRRRRR : Tree := .branch .a treeSlab2LLRRRRRL treeSlab2LLRRRRRR
theorem validSlab2LLRRRRR : check treeSlab2LLRRRRR ⟨750000000,1000000000,375000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRRL,validSlab2LLRRRRRR⟩

def treeSlab2LLRRRR : Tree := .branch .h treeSlab2LLRRRRL treeSlab2LLRRRRR
theorem validSlab2LLRRRR : check treeSlab2LLRRRR ⟨750000000,1000000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRL,validSlab2LLRRRRR⟩

def treeSlab2LLRRR : Tree := .branch .b treeSlab2LLRRRL treeSlab2LLRRRR
theorem validSlab2LLRRR : check treeSlab2LLRRR ⟨500000000,1000000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRL,validSlab2LLRRRR⟩

def treeSlab2LLRR : Tree := .branch .j treeSlab2LLRRL treeSlab2LLRRR
theorem validSlab2LLRR : check treeSlab2LLRR ⟨500000000,1000000000,250000000,500000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRL,validSlab2LLRRR⟩

def treeSlab2LLR : Tree := .branch .a treeSlab2LLRL treeSlab2LLRR
theorem validSlab2LLR : check treeSlab2LLR ⟨500000000,1000000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRL,validSlab2LLRR⟩

def treeSlab2LL : Tree := .branch .h treeSlab2LLL treeSlab2LLR
theorem validSlab2LL : check treeSlab2LL ⟨500000000,1000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLL,validSlab2LLR⟩

def treeSlab2LRLLLR : Tree := .branch .h treeSlab2LRLLLRL treeSlab2LRLLLRR
theorem validSlab2LRLLLR : check treeSlab2LRLLLR ⟨750000000,1000000000,0,250000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLLLRL,validSlab2LRLLLRR⟩

def treeSlab2LRLLL : Tree := .branch .b treeSlab2LRLLLL treeSlab2LRLLLR
theorem validSlab2LRLLL : check treeSlab2LRLLL ⟨500000000,1000000000,0,250000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLLLL,validSlab2LRLLLR⟩

def treeSlab2LRLL : Tree := .branch .j treeSlab2LRLLL treeSlab2LRLLR
theorem validSlab2LRLL : check treeSlab2LRLL ⟨500000000,1000000000,0,250000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLLL,validSlab2LRLLR⟩

def treeSlab2LRL : Tree := .branch .a treeSlab2LRLL treeSlab2LRLR
theorem validSlab2LRL : check treeSlab2LRL ⟨500000000,1000000000,0,250000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLL,validSlab2LRLR⟩

def treeSlab2LRRLLLRL : Tree := .branch .j treeSlab2LRRLLLRLL treeSlab2LRRLLLRLR
theorem validSlab2LRRLLLRL : check treeSlab2LRRLLLRL ⟨500000000,750000000,375000000,500000000,500000000,625000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLLRLL,validSlab2LRRLLLRLR⟩

def treeSlab2LRRLLLR : Tree := .branch .a treeSlab2LRRLLLRL treeSlab2LRRLLLRR
theorem validSlab2LRRLLLR : check treeSlab2LRRLLLR ⟨500000000,750000000,375000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLLRL,validSlab2LRRLLLRR⟩

def treeSlab2LRRLLL : Tree := .branch .h treeSlab2LRRLLLL treeSlab2LRRLLLR
theorem validSlab2LRRLLL : check treeSlab2LRRLLL ⟨500000000,750000000,250000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLLL,validSlab2LRRLLLR⟩

def treeSlab2LRRLLRR : Tree := .branch .a treeSlab2LRRLLRRL treeSlab2LRRLLRRR
theorem validSlab2LRRLLRR : check treeSlab2LRRLLRR ⟨750000000,1000000000,375000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLRRL,validSlab2LRRLLRRR⟩

def treeSlab2LRRLLR : Tree := .branch .h treeSlab2LRRLLRL treeSlab2LRRLLRR
theorem validSlab2LRRLLR : check treeSlab2LRRLLR ⟨750000000,1000000000,250000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLRL,validSlab2LRRLLRR⟩

def treeSlab2LRRLL : Tree := .branch .b treeSlab2LRRLLL treeSlab2LRRLLR
theorem validSlab2LRRLL : check treeSlab2LRRLL ⟨500000000,1000000000,250000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLL,validSlab2LRRLLR⟩

def treeSlab2LRRL : Tree := .branch .j treeSlab2LRRLL treeSlab2LRRLR
theorem validSlab2LRRL : check treeSlab2LRRL ⟨500000000,1000000000,250000000,500000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLL,validSlab2LRRLR⟩

def treeSlab2LRR : Tree := .branch .a treeSlab2LRRL treeSlab2LRRR
theorem validSlab2LRR : check treeSlab2LRR ⟨500000000,1000000000,250000000,500000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRL,validSlab2LRRR⟩

def treeSlab2LR : Tree := .branch .h treeSlab2LRL treeSlab2LRR
theorem validSlab2LR : check treeSlab2LR ⟨500000000,1000000000,0,500000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRL,validSlab2LRR⟩

def treeSlab2L : Tree := .branch .a treeSlab2LL treeSlab2LR
theorem validSlab2L : check treeSlab2L ⟨500000000,1000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LL,validSlab2LR⟩

def treeSlab2RLLLLLRL : Tree := .branch .b treeSlab2RLLLLLRLL treeSlab2RLLLLLRLR
theorem validSlab2RLLLLLRL : check treeSlab2RLLLLLRL ⟨500000000,750000000,500000000,625000000,125000000,250000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRLL,validSlab2RLLLLLRLR⟩

def treeSlab2RLLLLLRRLLR : Tree := .branch .j treeSlab2RLLLLLRRLLRL treeSlab2RLLLLLRRLLRR
theorem validSlab2RLLLLLRRLLR : check treeSlab2RLLLLLRRLLR ⟨500000000,625000000,500000000,562500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLLRL,validSlab2RLLLLLRRLLRR⟩

def treeSlab2RLLLLLRRLL : Tree := .branch .a treeSlab2RLLLLLRRLLL treeSlab2RLLLLLRRLLR
theorem validSlab2RLLLLLRRLL : check treeSlab2RLLLLLRRLL ⟨500000000,625000000,500000000,562500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLLL,validSlab2RLLLLLRRLLR⟩

def treeSlab2RLLLLLRRLRRL : Tree := .branch .b treeSlab2RLLLLLRRLRRLL treeSlab2RLLLLLRRLRRLR
theorem validSlab2RLLLLLRRLRRL : check treeSlab2RLLLLLRRLRRL ⟨500000000,625000000,562500000,625000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLRRLL,validSlab2RLLLLLRRLRRLR⟩

def treeSlab2RLLLLLRRLRR : Tree := .branch .j treeSlab2RLLLLLRRLRRL treeSlab2RLLLLLRRLRRR
theorem validSlab2RLLLLLRRLRR : check treeSlab2RLLLLLRRLRR ⟨500000000,625000000,562500000,625000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLRRL,validSlab2RLLLLLRRLRRR⟩

def treeSlab2RLLLLLRRLR : Tree := .branch .a treeSlab2RLLLLLRRLRL treeSlab2RLLLLLRRLRR
theorem validSlab2RLLLLLRRLR : check treeSlab2RLLLLLRRLR ⟨500000000,625000000,562500000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLRL,validSlab2RLLLLLRRLRR⟩

def treeSlab2RLLLLLRRL : Tree := .branch .h treeSlab2RLLLLLRRLL treeSlab2RLLLLLRRLR
theorem validSlab2RLLLLLRRL : check treeSlab2RLLLLLRRL ⟨500000000,625000000,500000000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLL,validSlab2RLLLLLRRLR⟩

def treeSlab2RLLLLLRRRLR : Tree := .branch .j treeSlab2RLLLLLRRRLRL treeSlab2RLLLLLRRRLRR
theorem validSlab2RLLLLLRRRLR : check treeSlab2RLLLLLRRRLR ⟨625000000,750000000,500000000,562500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRLRL,validSlab2RLLLLLRRRLRR⟩

def treeSlab2RLLLLLRRRL : Tree := .branch .a treeSlab2RLLLLLRRRLL treeSlab2RLLLLLRRRLR
theorem validSlab2RLLLLLRRRL : check treeSlab2RLLLLLRRRL ⟨625000000,750000000,500000000,562500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRLL,validSlab2RLLLLLRRRLR⟩

def treeSlab2RLLLLLRRRRRR : Tree := .branch .b treeSlab2RLLLLLRRRRRRL treeSlab2RLLLLLRRRRRRR
theorem validSlab2RLLLLLRRRRRR : check treeSlab2RLLLLLRRRRRR ⟨625000000,750000000,562500000,625000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRRRRL,validSlab2RLLLLLRRRRRRR⟩

def treeSlab2RLLLLLRRRRR : Tree := .branch .j treeSlab2RLLLLLRRRRRL treeSlab2RLLLLLRRRRRR
theorem validSlab2RLLLLLRRRRR : check treeSlab2RLLLLLRRRRR ⟨625000000,750000000,562500000,625000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRRRL,validSlab2RLLLLLRRRRRR⟩

def treeSlab2RLLLLLRRRR : Tree := .branch .a treeSlab2RLLLLLRRRRL treeSlab2RLLLLLRRRRR
theorem validSlab2RLLLLLRRRR : check treeSlab2RLLLLLRRRR ⟨625000000,750000000,562500000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRRL,validSlab2RLLLLLRRRRR⟩

def treeSlab2RLLLLLRRR : Tree := .branch .h treeSlab2RLLLLLRRRL treeSlab2RLLLLLRRRR
theorem validSlab2RLLLLLRRR : check treeSlab2RLLLLLRRR ⟨625000000,750000000,500000000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRL,validSlab2RLLLLLRRRR⟩

def treeSlab2RLLLLLRR : Tree := .branch .b treeSlab2RLLLLLRRL treeSlab2RLLLLLRRR
theorem validSlab2RLLLLLRR : check treeSlab2RLLLLLRR ⟨500000000,750000000,500000000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRL,validSlab2RLLLLLRRR⟩

def treeSlab2RLLLLLR : Tree := .branch .j treeSlab2RLLLLLRL treeSlab2RLLLLLRR
theorem validSlab2RLLLLLR : check treeSlab2RLLLLLR ⟨500000000,750000000,500000000,625000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRL,validSlab2RLLLLLRR⟩

def treeSlab2RLLLLL : Tree := .branch .a treeSlab2RLLLLLL treeSlab2RLLLLLR
theorem validSlab2RLLLLL : check treeSlab2RLLLLL ⟨500000000,750000000,500000000,625000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLL,validSlab2RLLLLLR⟩

def treeSlab2RLLLLRRRLLRL : Tree := .branch .b treeSlab2RLLLLRRRLLRLL treeSlab2RLLLLRRRLLRLR
theorem validSlab2RLLLLRRRLLRL : check treeSlab2RLLLLRRRLLRL ⟨500000000,625000000,625000000,687500000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLLRLL,validSlab2RLLLLRRRLLRLR⟩

def treeSlab2RLLLLRRRLLR : Tree := .branch .j treeSlab2RLLLLRRRLLRL treeSlab2RLLLLRRRLLRR
theorem validSlab2RLLLLRRRLLR : check treeSlab2RLLLLRRRLLR ⟨500000000,625000000,625000000,687500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLLRL,validSlab2RLLLLRRRLLRR⟩

def treeSlab2RLLLLRRRLL : Tree := .branch .a treeSlab2RLLLLRRRLLL treeSlab2RLLLLRRRLLR
theorem validSlab2RLLLLRRRLL : check treeSlab2RLLLLRRRLL ⟨500000000,625000000,625000000,687500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLLL,validSlab2RLLLLRRRLLR⟩

def treeSlab2RLLLLRRRLRRLL : Tree := .branch .h treeSlab2RLLLLRRRLRRLLL treeSlab2RLLLLRRRLRRLLR
theorem validSlab2RLLLLRRRLRRLL : check treeSlab2RLLLLRRRLRRLL ⟨500000000,562500000,687500000,750000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLRRLLL,validSlab2RLLLLRRRLRRLLR⟩

def treeSlab2RLLLLRRRLRRLR : Tree := .branch .h treeSlab2RLLLLRRRLRRLRL treeSlab2RLLLLRRRLRRLRR
theorem validSlab2RLLLLRRRLRRLR : check treeSlab2RLLLLRRRLRRLR ⟨562500000,625000000,687500000,750000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLRRLRL,validSlab2RLLLLRRRLRRLRR⟩

def treeSlab2RLLLLRRRLRRL : Tree := .branch .b treeSlab2RLLLLRRRLRRLL treeSlab2RLLLLRRRLRRLR
theorem validSlab2RLLLLRRRLRRL : check treeSlab2RLLLLRRRLRRL ⟨500000000,625000000,687500000,750000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLRRLL,validSlab2RLLLLRRRLRRLR⟩

def treeSlab2RLLLLRRRLRRR : Tree := .branch .b treeSlab2RLLLLRRRLRRRL treeSlab2RLLLLRRRLRRRR
theorem validSlab2RLLLLRRRLRRR : check treeSlab2RLLLLRRRLRRR ⟨500000000,625000000,687500000,750000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLRRRL,validSlab2RLLLLRRRLRRRR⟩

def treeSlab2RLLLLRRRLRR : Tree := .branch .j treeSlab2RLLLLRRRLRRL treeSlab2RLLLLRRRLRRR
theorem validSlab2RLLLLRRRLRR : check treeSlab2RLLLLRRRLRR ⟨500000000,625000000,687500000,750000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLRRL,validSlab2RLLLLRRRLRRR⟩

def treeSlab2RLLLLRRRLR : Tree := .branch .a treeSlab2RLLLLRRRLRL treeSlab2RLLLLRRRLRR
theorem validSlab2RLLLLRRRLR : check treeSlab2RLLLLRRRLR ⟨500000000,625000000,687500000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLRL,validSlab2RLLLLRRRLRR⟩

def treeSlab2RLLLLRRRL : Tree := .branch .h treeSlab2RLLLLRRRLL treeSlab2RLLLLRRRLR
theorem validSlab2RLLLLRRRL : check treeSlab2RLLLLRRRL ⟨500000000,625000000,625000000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLL,validSlab2RLLLLRRRLR⟩

def treeSlab2RLLLLRRRRLRR : Tree := .branch .b treeSlab2RLLLLRRRRLRRL treeSlab2RLLLLRRRRLRRR
theorem validSlab2RLLLLRRRRLRR : check treeSlab2RLLLLRRRRLRR ⟨625000000,750000000,625000000,687500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRLRRL,validSlab2RLLLLRRRRLRRR⟩

def treeSlab2RLLLLRRRRLR : Tree := .branch .j treeSlab2RLLLLRRRRLRL treeSlab2RLLLLRRRRLRR
theorem validSlab2RLLLLRRRRLR : check treeSlab2RLLLLRRRRLR ⟨625000000,750000000,625000000,687500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRLRL,validSlab2RLLLLRRRRLRR⟩

def treeSlab2RLLLLRRRRL : Tree := .branch .a treeSlab2RLLLLRRRRLL treeSlab2RLLLLRRRRLR
theorem validSlab2RLLLLRRRRL : check treeSlab2RLLLLRRRRL ⟨625000000,750000000,625000000,687500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRLL,validSlab2RLLLLRRRRLR⟩

def treeSlab2RLLLLRRRRRRRL : Tree := .branch .h treeSlab2RLLLLRRRRRRRLL treeSlab2RLLLLRRRRRRRLR
theorem validSlab2RLLLLRRRRRRRL : check treeSlab2RLLLLRRRRRRRL ⟨625000000,687500000,687500000,750000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRRRRLL,validSlab2RLLLLRRRRRRRLR⟩

def treeSlab2RLLLLRRRRRRR : Tree := .branch .b treeSlab2RLLLLRRRRRRRL treeSlab2RLLLLRRRRRRRR
theorem validSlab2RLLLLRRRRRRR : check treeSlab2RLLLLRRRRRRR ⟨625000000,750000000,687500000,750000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRRRRL,validSlab2RLLLLRRRRRRRR⟩

def treeSlab2RLLLLRRRRRR : Tree := .branch .j treeSlab2RLLLLRRRRRRL treeSlab2RLLLLRRRRRRR
theorem validSlab2RLLLLRRRRRR : check treeSlab2RLLLLRRRRRR ⟨625000000,750000000,687500000,750000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRRRL,validSlab2RLLLLRRRRRRR⟩

def treeSlab2RLLLLRRRRR : Tree := .branch .a treeSlab2RLLLLRRRRRL treeSlab2RLLLLRRRRRR
theorem validSlab2RLLLLRRRRR : check treeSlab2RLLLLRRRRR ⟨625000000,750000000,687500000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRRL,validSlab2RLLLLRRRRRR⟩

def treeSlab2RLLLLRRRR : Tree := .branch .h treeSlab2RLLLLRRRRL treeSlab2RLLLLRRRRR
theorem validSlab2RLLLLRRRR : check treeSlab2RLLLLRRRR ⟨625000000,750000000,625000000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRRL,validSlab2RLLLLRRRRR⟩

def treeSlab2RLLLLRRR : Tree := .branch .b treeSlab2RLLLLRRRL treeSlab2RLLLLRRRR
theorem validSlab2RLLLLRRR : check treeSlab2RLLLLRRR ⟨500000000,750000000,625000000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRL,validSlab2RLLLLRRRR⟩

def treeSlab2RLLLLRR : Tree := .branch .j treeSlab2RLLLLRRL treeSlab2RLLLLRRR
theorem validSlab2RLLLLRR : check treeSlab2RLLLLRR ⟨500000000,750000000,625000000,750000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRL,validSlab2RLLLLRRR⟩

def treeSlab2RLLLLR : Tree := .branch .a treeSlab2RLLLLRL treeSlab2RLLLLRR
theorem validSlab2RLLLLR : check treeSlab2RLLLLR ⟨500000000,750000000,625000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRL,validSlab2RLLLLRR⟩

def treeSlab2RLLLL : Tree := .branch .h treeSlab2RLLLLL treeSlab2RLLLLR
theorem validSlab2RLLLL : check treeSlab2RLLLL ⟨500000000,750000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLL,validSlab2RLLLLR⟩

def treeSlab2RLLLRRR : Tree := .branch .j treeSlab2RLLLRRRL treeSlab2RLLLRRRR
theorem validSlab2RLLLRRR : check treeSlab2RLLLRRR ⟨750000000,1000000000,625000000,750000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLRRRL,validSlab2RLLLRRRR⟩

def treeSlab2RLLLRR : Tree := .branch .a treeSlab2RLLLRRL treeSlab2RLLLRRR
theorem validSlab2RLLLRR : check treeSlab2RLLLRR ⟨750000000,1000000000,625000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLRRL,validSlab2RLLLRRR⟩

def treeSlab2RLLLR : Tree := .branch .h treeSlab2RLLLRL treeSlab2RLLLRR
theorem validSlab2RLLLR : check treeSlab2RLLLR ⟨750000000,1000000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLRL,validSlab2RLLLRR⟩

def treeSlab2RLLL : Tree := .branch .b treeSlab2RLLLL treeSlab2RLLLR
theorem validSlab2RLLL : check treeSlab2RLLL ⟨500000000,1000000000,500000000,750000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLL,validSlab2RLLLR⟩

def treeSlab2RLLRLLLLLLL : Tree := .branch .a treeSlab2RLLRLLLLLLLL treeSlab2RLLRLLLLLLLR
theorem validSlab2RLLRLLLLLLL : check treeSlab2RLLRLLLLLLL ⟨500000000,625000000,500000000,562500000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLLLLL,validSlab2RLLRLLLLLLLR⟩

def treeSlab2RLLRLLLLLL : Tree := .branch .h treeSlab2RLLRLLLLLLL treeSlab2RLLRLLLLLLR
theorem validSlab2RLLRLLLLLL : check treeSlab2RLLRLLLLLL ⟨500000000,625000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLLLL,validSlab2RLLRLLLLLLR⟩

def treeSlab2RLLRLLLLL : Tree := .branch .b treeSlab2RLLRLLLLLL treeSlab2RLLRLLLLLR
theorem validSlab2RLLRLLLLL : check treeSlab2RLLRLLLLL ⟨500000000,750000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLLL,validSlab2RLLRLLLLLR⟩

def treeSlab2RLLRLLLLRLLLLL : Tree := .branch .h treeSlab2RLLRLLLLRLLLLLL treeSlab2RLLRLLLLRLLLLLR
theorem validSlab2RLLRLLLLRLLLLL : check treeSlab2RLLRLLLLRLLLLL ⟨500000000,562500000,500000000,562500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLLLLL,validSlab2RLLRLLLLRLLLLLR⟩

def treeSlab2RLLRLLLLRLLLLR : Tree := .branch .h treeSlab2RLLRLLLLRLLLLRL treeSlab2RLLRLLLLRLLLLRR
theorem validSlab2RLLRLLLLRLLLLR : check treeSlab2RLLRLLLLRLLLLR ⟨562500000,625000000,500000000,562500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLLLRL,validSlab2RLLRLLLLRLLLLRR⟩

def treeSlab2RLLRLLLLRLLLL : Tree := .branch .b treeSlab2RLLRLLLLRLLLLL treeSlab2RLLRLLLLRLLLLR
theorem validSlab2RLLRLLLLRLLLL : check treeSlab2RLLRLLLLRLLLL ⟨500000000,625000000,500000000,562500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLLLL,validSlab2RLLRLLLLRLLLLR⟩

def treeSlab2RLLRLLLLRLLL : Tree := .branch .j treeSlab2RLLRLLLLRLLLL treeSlab2RLLRLLLLRLLLR
theorem validSlab2RLLRLLLLRLLL : check treeSlab2RLLRLLLLRLLL ⟨500000000,625000000,500000000,562500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLLL,validSlab2RLLRLLLLRLLLR⟩

def treeSlab2RLLRLLLLRLLRLL : Tree := .branch .h treeSlab2RLLRLLLLRLLRLLL treeSlab2RLLRLLLLRLLRLLR
theorem validSlab2RLLRLLLLRLLRLL : check treeSlab2RLLRLLLLRLLRLL ⟨500000000,562500000,500000000,562500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLRLLL,validSlab2RLLRLLLLRLLRLLR⟩

def treeSlab2RLLRLLLLRLLRLR : Tree := .branch .h treeSlab2RLLRLLLLRLLRLRL treeSlab2RLLRLLLLRLLRLRR
theorem validSlab2RLLRLLLLRLLRLR : check treeSlab2RLLRLLLLRLLRLR ⟨562500000,625000000,500000000,562500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLRLRL,validSlab2RLLRLLLLRLLRLRR⟩

def treeSlab2RLLRLLLLRLLRL : Tree := .branch .b treeSlab2RLLRLLLLRLLRLL treeSlab2RLLRLLLLRLLRLR
theorem validSlab2RLLRLLLLRLLRL : check treeSlab2RLLRLLLLRLLRL ⟨500000000,625000000,500000000,562500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLRLL,validSlab2RLLRLLLLRLLRLR⟩

def treeSlab2RLLRLLLLRLLR : Tree := .branch .j treeSlab2RLLRLLLLRLLRL treeSlab2RLLRLLLLRLLRR
theorem validSlab2RLLRLLLLRLLR : check treeSlab2RLLRLLLLRLLR ⟨500000000,625000000,500000000,562500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLRL,validSlab2RLLRLLLLRLLRR⟩

def treeSlab2RLLRLLLLRLL : Tree := .branch .a treeSlab2RLLRLLLLRLLL treeSlab2RLLRLLLLRLLR
theorem validSlab2RLLRLLLLRLL : check treeSlab2RLLRLLLLRLL ⟨500000000,625000000,500000000,562500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLL,validSlab2RLLRLLLLRLLR⟩

def treeSlab2RLLRLLLLRLRLLLR : Tree := .branch .a treeSlab2RLLRLLLLRLRLLLRL treeSlab2RLLRLLLLRLRLLLRR
theorem validSlab2RLLRLLLLRLRLLLR : check treeSlab2RLLRLLLLRLRLLLR ⟨500000000,562500000,593750000,625000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRLLLRL,validSlab2RLLRLLLLRLRLLLRR⟩

def treeSlab2RLLRLLLLRLRLLL : Tree := .branch .h treeSlab2RLLRLLLLRLRLLLL treeSlab2RLLRLLLLRLRLLLR
theorem validSlab2RLLRLLLLRLRLLL : check treeSlab2RLLRLLLLRLRLLL ⟨500000000,562500000,562500000,625000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRLLLL,validSlab2RLLRLLLLRLRLLLR⟩

def treeSlab2RLLRLLLLRLRLLR : Tree := .branch .h treeSlab2RLLRLLLLRLRLLRL treeSlab2RLLRLLLLRLRLLRR
theorem validSlab2RLLRLLLLRLRLLR : check treeSlab2RLLRLLLLRLRLLR ⟨562500000,625000000,562500000,625000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRLLRL,validSlab2RLLRLLLLRLRLLRR⟩

def treeSlab2RLLRLLLLRLRLL : Tree := .branch .b treeSlab2RLLRLLLLRLRLLL treeSlab2RLLRLLLLRLRLLR
theorem validSlab2RLLRLLLLRLRLL : check treeSlab2RLLRLLLLRLRLL ⟨500000000,625000000,562500000,625000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRLLL,validSlab2RLLRLLLLRLRLLR⟩

def treeSlab2RLLRLLLLRLRL : Tree := .branch .j treeSlab2RLLRLLLLRLRLL treeSlab2RLLRLLLLRLRLR
theorem validSlab2RLLRLLLLRLRL : check treeSlab2RLLRLLLLRLRL ⟨500000000,625000000,562500000,625000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRLL,validSlab2RLLRLLLLRLRLR⟩

def treeSlab2RLLRLLLLRLRRLLR : Tree := .branch .a treeSlab2RLLRLLLLRLRRLLRL treeSlab2RLLRLLLLRLRRLLRR
theorem validSlab2RLLRLLLLRLRRLLR : check treeSlab2RLLRLLLLRLRRLLR ⟨500000000,562500000,593750000,625000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRLLRL,validSlab2RLLRLLLLRLRRLLRR⟩

def treeSlab2RLLRLLLLRLRRLL : Tree := .branch .h treeSlab2RLLRLLLLRLRRLLL treeSlab2RLLRLLLLRLRRLLR
theorem validSlab2RLLRLLLLRLRRLL : check treeSlab2RLLRLLLLRLRRLL ⟨500000000,562500000,562500000,625000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRLLL,validSlab2RLLRLLLLRLRRLLR⟩

def treeSlab2RLLRLLLLRLRRLR : Tree := .branch .h treeSlab2RLLRLLLLRLRRLRL treeSlab2RLLRLLLLRLRRLRR
theorem validSlab2RLLRLLLLRLRRLR : check treeSlab2RLLRLLLLRLRRLR ⟨562500000,625000000,562500000,625000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRLRL,validSlab2RLLRLLLLRLRRLRR⟩

def treeSlab2RLLRLLLLRLRRL : Tree := .branch .b treeSlab2RLLRLLLLRLRRLL treeSlab2RLLRLLLLRLRRLR
theorem validSlab2RLLRLLLLRLRRL : check treeSlab2RLLRLLLLRLRRL ⟨500000000,625000000,562500000,625000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRLL,validSlab2RLLRLLLLRLRRLR⟩

def treeSlab2RLLRLLLLRLRRR : Tree := .branch .b treeSlab2RLLRLLLLRLRRRL treeSlab2RLLRLLLLRLRRRR
theorem validSlab2RLLRLLLLRLRRR : check treeSlab2RLLRLLLLRLRRR ⟨500000000,625000000,562500000,625000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRRL,validSlab2RLLRLLLLRLRRRR⟩

def treeSlab2RLLRLLLLRLRR : Tree := .branch .j treeSlab2RLLRLLLLRLRRL treeSlab2RLLRLLLLRLRRR
theorem validSlab2RLLRLLLLRLRR : check treeSlab2RLLRLLLLRLRR ⟨500000000,625000000,562500000,625000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRL,validSlab2RLLRLLLLRLRRR⟩

def treeSlab2RLLRLLLLRLR : Tree := .branch .a treeSlab2RLLRLLLLRLRL treeSlab2RLLRLLLLRLRR
theorem validSlab2RLLRLLLLRLR : check treeSlab2RLLRLLLLRLR ⟨500000000,625000000,562500000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRL,validSlab2RLLRLLLLRLRR⟩

def treeSlab2RLLRLLLLRL : Tree := .branch .h treeSlab2RLLRLLLLRLL treeSlab2RLLRLLLLRLR
theorem validSlab2RLLRLLLLRL : check treeSlab2RLLRLLLLRL ⟨500000000,625000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLL,validSlab2RLLRLLLLRLR⟩

def treeSlab2RLLRLLLLRRLLRR : Tree := .branch .h treeSlab2RLLRLLLLRRLLRRL treeSlab2RLLRLLLLRRLLRRR
theorem validSlab2RLLRLLLLRRLLRR : check treeSlab2RLLRLLLLRRLLRR ⟨687500000,750000000,500000000,562500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLLRRL,validSlab2RLLRLLLLRRLLRRR⟩

def treeSlab2RLLRLLLLRRLLR : Tree := .branch .b treeSlab2RLLRLLLLRRLLRL treeSlab2RLLRLLLLRRLLRR
theorem validSlab2RLLRLLLLRRLLR : check treeSlab2RLLRLLLLRRLLR ⟨625000000,750000000,500000000,562500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLLRL,validSlab2RLLRLLLLRRLLRR⟩

def treeSlab2RLLRLLLLRRLL : Tree := .branch .j treeSlab2RLLRLLLLRRLLL treeSlab2RLLRLLLLRRLLR
theorem validSlab2RLLRLLLLRRLL : check treeSlab2RLLRLLLLRRLL ⟨625000000,750000000,500000000,562500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLLL,validSlab2RLLRLLLLRRLLR⟩

def treeSlab2RLLRLLLLRRLRR : Tree := .branch .b treeSlab2RLLRLLLLRRLRRL treeSlab2RLLRLLLLRRLRRR
theorem validSlab2RLLRLLLLRRLRR : check treeSlab2RLLRLLLLRRLRR ⟨625000000,750000000,500000000,562500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLRRL,validSlab2RLLRLLLLRRLRRR⟩

def treeSlab2RLLRLLLLRRLR : Tree := .branch .j treeSlab2RLLRLLLLRRLRL treeSlab2RLLRLLLLRRLRR
theorem validSlab2RLLRLLLLRRLR : check treeSlab2RLLRLLLLRRLR ⟨625000000,750000000,500000000,562500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLRL,validSlab2RLLRLLLLRRLRR⟩

def treeSlab2RLLRLLLLRRL : Tree := .branch .a treeSlab2RLLRLLLLRRLL treeSlab2RLLRLLLLRRLR
theorem validSlab2RLLRLLLLRRL : check treeSlab2RLLRLLLLRRL ⟨625000000,750000000,500000000,562500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLL,validSlab2RLLRLLLLRRLR⟩

def treeSlab2RLLRLLLLRRRLRL : Tree := .branch .h treeSlab2RLLRLLLLRRRLRLL treeSlab2RLLRLLLLRRRLRLR
theorem validSlab2RLLRLLLLRRRLRL : check treeSlab2RLLRLLLLRRRLRL ⟨625000000,687500000,562500000,625000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRLRLL,validSlab2RLLRLLLLRRRLRLR⟩

def treeSlab2RLLRLLLLRRRLRR : Tree := .branch .h treeSlab2RLLRLLLLRRRLRRL treeSlab2RLLRLLLLRRRLRRR
theorem validSlab2RLLRLLLLRRRLRR : check treeSlab2RLLRLLLLRRRLRR ⟨687500000,750000000,562500000,625000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRLRRL,validSlab2RLLRLLLLRRRLRRR⟩

def treeSlab2RLLRLLLLRRRLR : Tree := .branch .b treeSlab2RLLRLLLLRRRLRL treeSlab2RLLRLLLLRRRLRR
theorem validSlab2RLLRLLLLRRRLR : check treeSlab2RLLRLLLLRRRLR ⟨625000000,750000000,562500000,625000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRLRL,validSlab2RLLRLLLLRRRLRR⟩

def treeSlab2RLLRLLLLRRRL : Tree := .branch .j treeSlab2RLLRLLLLRRRLL treeSlab2RLLRLLLLRRRLR
theorem validSlab2RLLRLLLLRRRL : check treeSlab2RLLRLLLLRRRL ⟨625000000,750000000,562500000,625000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRLL,validSlab2RLLRLLLLRRRLR⟩

def treeSlab2RLLRLLLLRRRRRL : Tree := .branch .h treeSlab2RLLRLLLLRRRRRLL treeSlab2RLLRLLLLRRRRRLR
theorem validSlab2RLLRLLLLRRRRRL : check treeSlab2RLLRLLLLRRRRRL ⟨625000000,687500000,562500000,625000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRRRLL,validSlab2RLLRLLLLRRRRRLR⟩

def treeSlab2RLLRLLLLRRRRRR : Tree := .branch .h treeSlab2RLLRLLLLRRRRRRL treeSlab2RLLRLLLLRRRRRRR
theorem validSlab2RLLRLLLLRRRRRR : check treeSlab2RLLRLLLLRRRRRR ⟨687500000,750000000,562500000,625000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRRRRL,validSlab2RLLRLLLLRRRRRRR⟩

def treeSlab2RLLRLLLLRRRRR : Tree := .branch .b treeSlab2RLLRLLLLRRRRRL treeSlab2RLLRLLLLRRRRRR
theorem validSlab2RLLRLLLLRRRRR : check treeSlab2RLLRLLLLRRRRR ⟨625000000,750000000,562500000,625000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRRRL,validSlab2RLLRLLLLRRRRRR⟩

def treeSlab2RLLRLLLLRRRR : Tree := .branch .j treeSlab2RLLRLLLLRRRRL treeSlab2RLLRLLLLRRRRR
theorem validSlab2RLLRLLLLRRRR : check treeSlab2RLLRLLLLRRRR ⟨625000000,750000000,562500000,625000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRRL,validSlab2RLLRLLLLRRRRR⟩

def treeSlab2RLLRLLLLRRR : Tree := .branch .a treeSlab2RLLRLLLLRRRL treeSlab2RLLRLLLLRRRR
theorem validSlab2RLLRLLLLRRR : check treeSlab2RLLRLLLLRRR ⟨625000000,750000000,562500000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRL,validSlab2RLLRLLLLRRRR⟩

def treeSlab2RLLRLLLLRR : Tree := .branch .h treeSlab2RLLRLLLLRRL treeSlab2RLLRLLLLRRR
theorem validSlab2RLLRLLLLRR : check treeSlab2RLLRLLLLRR ⟨625000000,750000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRL,validSlab2RLLRLLLLRRR⟩

def treeSlab2RLLRLLLLR : Tree := .branch .b treeSlab2RLLRLLLLRL treeSlab2RLLRLLLLRR
theorem validSlab2RLLRLLLLR : check treeSlab2RLLRLLLLR ⟨500000000,750000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRL,validSlab2RLLRLLLLRR⟩

def treeSlab2RLLRLLLL : Tree := .branch .j treeSlab2RLLRLLLLL treeSlab2RLLRLLLLR
theorem validSlab2RLLRLLLL : check treeSlab2RLLRLLLL ⟨500000000,750000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLL,validSlab2RLLRLLLLR⟩

def treeSlab2RLLRLLLRLL : Tree := .branch .h treeSlab2RLLRLLLRLLL treeSlab2RLLRLLLRLLR
theorem validSlab2RLLRLLLRLL : check treeSlab2RLLRLLLRLL ⟨500000000,625000000,500000000,625000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRLLL,validSlab2RLLRLLLRLLR⟩

def treeSlab2RLLRLLLRL : Tree := .branch .b treeSlab2RLLRLLLRLL treeSlab2RLLRLLLRLR
theorem validSlab2RLLRLLLRL : check treeSlab2RLLRLLLRL ⟨500000000,750000000,500000000,625000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRLL,validSlab2RLLRLLLRLR⟩

def treeSlab2RLLRLLLRRLLLL : Tree := .branch .b treeSlab2RLLRLLLRRLLLLL treeSlab2RLLRLLLRRLLLLR
theorem validSlab2RLLRLLLRRLLLL : check treeSlab2RLLRLLLRRLLLL ⟨500000000,625000000,500000000,562500000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLLLLL,validSlab2RLLRLLLRRLLLLR⟩

def treeSlab2RLLRLLLRRLLL : Tree := .branch .j treeSlab2RLLRLLLRRLLLL treeSlab2RLLRLLLRRLLLR
theorem validSlab2RLLRLLLRRLLL : check treeSlab2RLLRLLLRRLLL ⟨500000000,625000000,500000000,562500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLLLL,validSlab2RLLRLLLRRLLLR⟩

def treeSlab2RLLRLLLRRLL : Tree := .branch .a treeSlab2RLLRLLLRRLLL treeSlab2RLLRLLLRRLLR
theorem validSlab2RLLRLLLRRLL : check treeSlab2RLLRLLLRRLL ⟨500000000,625000000,500000000,562500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLLL,validSlab2RLLRLLLRRLLR⟩

def treeSlab2RLLRLLLRRLRLLL : Tree := .branch .h treeSlab2RLLRLLLRRLRLLLL treeSlab2RLLRLLLRRLRLLLR
theorem validSlab2RLLRLLLRRLRLLL : check treeSlab2RLLRLLLRRLRLLL ⟨500000000,562500000,562500000,625000000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLRLLLL,validSlab2RLLRLLLRRLRLLLR⟩

def treeSlab2RLLRLLLRRLRLL : Tree := .branch .b treeSlab2RLLRLLLRRLRLLL treeSlab2RLLRLLLRRLRLLR
theorem validSlab2RLLRLLLRRLRLL : check treeSlab2RLLRLLLRRLRLL ⟨500000000,625000000,562500000,625000000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLRLLL,validSlab2RLLRLLLRRLRLLR⟩

def treeSlab2RLLRLLLRRLRL : Tree := .branch .j treeSlab2RLLRLLLRRLRLL treeSlab2RLLRLLLRRLRLR
theorem validSlab2RLLRLLLRRLRL : check treeSlab2RLLRLLLRRLRL ⟨500000000,625000000,562500000,625000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLRLL,validSlab2RLLRLLLRRLRLR⟩

def treeSlab2RLLRLLLRRLRR : Tree := .branch .j treeSlab2RLLRLLLRRLRRL treeSlab2RLLRLLLRRLRRR
theorem validSlab2RLLRLLLRRLRR : check treeSlab2RLLRLLLRRLRR ⟨500000000,625000000,562500000,625000000,437500000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLRRL,validSlab2RLLRLLLRRLRRR⟩

def treeSlab2RLLRLLLRRLR : Tree := .branch .a treeSlab2RLLRLLLRRLRL treeSlab2RLLRLLLRRLRR
theorem validSlab2RLLRLLLRRLR : check treeSlab2RLLRLLLRRLR ⟨500000000,625000000,562500000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLRL,validSlab2RLLRLLLRRLRR⟩

def treeSlab2RLLRLLLRRL : Tree := .branch .h treeSlab2RLLRLLLRRLL treeSlab2RLLRLLLRRLR
theorem validSlab2RLLRLLLRRL : check treeSlab2RLLRLLLRRL ⟨500000000,625000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLL,validSlab2RLLRLLLRRLR⟩

def treeSlab2RLLRLLLRRRLL : Tree := .branch .j treeSlab2RLLRLLLRRRLLL treeSlab2RLLRLLLRRRLLR
theorem validSlab2RLLRLLLRRRLL : check treeSlab2RLLRLLLRRRLL ⟨625000000,750000000,500000000,562500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRRLLL,validSlab2RLLRLLLRRRLLR⟩

def treeSlab2RLLRLLLRRRL : Tree := .branch .a treeSlab2RLLRLLLRRRLL treeSlab2RLLRLLLRRRLR
theorem validSlab2RLLRLLLRRRL : check treeSlab2RLLRLLLRRRL ⟨625000000,750000000,500000000,562500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRRLL,validSlab2RLLRLLLRRRLR⟩

def treeSlab2RLLRLLLRRRRLR : Tree := .branch .b treeSlab2RLLRLLLRRRRLRL treeSlab2RLLRLLLRRRRLRR
theorem validSlab2RLLRLLLRRRRLR : check treeSlab2RLLRLLLRRRRLR ⟨625000000,750000000,562500000,625000000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRRRLRL,validSlab2RLLRLLLRRRRLRR⟩

def treeSlab2RLLRLLLRRRRL : Tree := .branch .j treeSlab2RLLRLLLRRRRLL treeSlab2RLLRLLLRRRRLR
theorem validSlab2RLLRLLLRRRRL : check treeSlab2RLLRLLLRRRRL ⟨625000000,750000000,562500000,625000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRRRLL,validSlab2RLLRLLLRRRRLR⟩

def treeSlab2RLLRLLLRRRR : Tree := .branch .a treeSlab2RLLRLLLRRRRL treeSlab2RLLRLLLRRRRR
theorem validSlab2RLLRLLLRRRR : check treeSlab2RLLRLLLRRRR ⟨625000000,750000000,562500000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRRRL,validSlab2RLLRLLLRRRRR⟩

def treeSlab2RLLRLLLRRR : Tree := .branch .h treeSlab2RLLRLLLRRRL treeSlab2RLLRLLLRRRR
theorem validSlab2RLLRLLLRRR : check treeSlab2RLLRLLLRRR ⟨625000000,750000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRRL,validSlab2RLLRLLLRRRR⟩

def treeSlab2RLLRLLLRR : Tree := .branch .b treeSlab2RLLRLLLRRL treeSlab2RLLRLLLRRR
theorem validSlab2RLLRLLLRR : check treeSlab2RLLRLLLRR ⟨500000000,750000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRL,validSlab2RLLRLLLRRR⟩

def treeSlab2RLLRLLLR : Tree := .branch .j treeSlab2RLLRLLLRL treeSlab2RLLRLLLRR
theorem validSlab2RLLRLLLR : check treeSlab2RLLRLLLR ⟨500000000,750000000,500000000,625000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRL,validSlab2RLLRLLLRR⟩

def treeSlab2RLLRLLL : Tree := .branch .a treeSlab2RLLRLLLL treeSlab2RLLRLLLR
theorem validSlab2RLLRLLL : check treeSlab2RLLRLLL ⟨500000000,750000000,500000000,625000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLL,validSlab2RLLRLLLR⟩

def treeSlab2RLLRLLRLLL : Tree := .branch .h treeSlab2RLLRLLRLLLL treeSlab2RLLRLLRLLLR
theorem validSlab2RLLRLLRLLL : check treeSlab2RLLRLLRLLL ⟨500000000,625000000,625000000,750000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLLLL,validSlab2RLLRLLRLLLR⟩

def treeSlab2RLLRLLRLL : Tree := .branch .b treeSlab2RLLRLLRLLL treeSlab2RLLRLLRLLR
theorem validSlab2RLLRLLRLL : check treeSlab2RLLRLLRLL ⟨500000000,750000000,625000000,750000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLLL,validSlab2RLLRLLRLLR⟩

def treeSlab2RLLRLLRLRLLLLLL : Tree := .branch .a treeSlab2RLLRLLRLRLLLLLLL treeSlab2RLLRLLRLRLLLLLLR
theorem validSlab2RLLRLLRLRLLLLLL : check treeSlab2RLLRLLRLRLLLLLL ⟨500000000,562500000,625000000,656250000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLLLLL,validSlab2RLLRLLRLRLLLLLLR⟩

def treeSlab2RLLRLLRLRLLLLLR : Tree := .branch .a treeSlab2RLLRLLRLRLLLLLRL treeSlab2RLLRLLRLRLLLLLRR
theorem validSlab2RLLRLLRLRLLLLLR : check treeSlab2RLLRLLRLRLLLLLR ⟨500000000,562500000,656250000,687500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLLLRL,validSlab2RLLRLLRLRLLLLLRR⟩

def treeSlab2RLLRLLRLRLLLLL : Tree := .branch .h treeSlab2RLLRLLRLRLLLLLL treeSlab2RLLRLLRLRLLLLLR
theorem validSlab2RLLRLLRLRLLLLL : check treeSlab2RLLRLLRLRLLLLL ⟨500000000,562500000,625000000,687500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLLLL,validSlab2RLLRLLRLRLLLLLR⟩

def treeSlab2RLLRLLRLRLLLLR : Tree := .branch .h treeSlab2RLLRLLRLRLLLLRL treeSlab2RLLRLLRLRLLLLRR
theorem validSlab2RLLRLLRLRLLLLR : check treeSlab2RLLRLLRLRLLLLR ⟨562500000,625000000,625000000,687500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLLRL,validSlab2RLLRLLRLRLLLLRR⟩

def treeSlab2RLLRLLRLRLLLL : Tree := .branch .b treeSlab2RLLRLLRLRLLLLL treeSlab2RLLRLLRLRLLLLR
theorem validSlab2RLLRLLRLRLLLL : check treeSlab2RLLRLLRLRLLLL ⟨500000000,625000000,625000000,687500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLLL,validSlab2RLLRLLRLRLLLLR⟩

def treeSlab2RLLRLLRLRLLLRRR : Tree := .branch .a treeSlab2RLLRLLRLRLLLRRRL treeSlab2RLLRLLRLRLLLRRRR
theorem validSlab2RLLRLLRLRLLLRRR : check treeSlab2RLLRLLRLRLLLRRR ⟨562500000,625000000,656250000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLRRRL,validSlab2RLLRLLRLRLLLRRRR⟩

def treeSlab2RLLRLLRLRLLLRR : Tree := .branch .h treeSlab2RLLRLLRLRLLLRRL treeSlab2RLLRLLRLRLLLRRR
theorem validSlab2RLLRLLRLRLLLRR : check treeSlab2RLLRLLRLRLLLRR ⟨562500000,625000000,625000000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLRRL,validSlab2RLLRLLRLRLLLRRR⟩

def treeSlab2RLLRLLRLRLLLR : Tree := .branch .b treeSlab2RLLRLLRLRLLLRL treeSlab2RLLRLLRLRLLLRR
theorem validSlab2RLLRLLRLRLLLR : check treeSlab2RLLRLLRLRLLLR ⟨500000000,625000000,625000000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLRL,validSlab2RLLRLLRLRLLLRR⟩

def treeSlab2RLLRLLRLRLLL : Tree := .branch .j treeSlab2RLLRLLRLRLLLL treeSlab2RLLRLLRLRLLLR
theorem validSlab2RLLRLLRLRLLL : check treeSlab2RLLRLLRLRLLL ⟨500000000,625000000,625000000,687500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLL,validSlab2RLLRLLRLRLLLR⟩

def treeSlab2RLLRLLRLRLLRLLL : Tree := .branch .a treeSlab2RLLRLLRLRLLRLLLL treeSlab2RLLRLLRLRLLRLLLR
theorem validSlab2RLLRLLRLRLLRLLL : check treeSlab2RLLRLLRLRLLRLLL ⟨500000000,562500000,625000000,656250000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRLLLL,validSlab2RLLRLLRLRLLRLLLR⟩

def treeSlab2RLLRLLRLRLLRLLR : Tree := .branch .a treeSlab2RLLRLLRLRLLRLLRL treeSlab2RLLRLLRLRLLRLLRR
theorem validSlab2RLLRLLRLRLLRLLR : check treeSlab2RLLRLLRLRLLRLLR ⟨500000000,562500000,656250000,687500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRLLRL,validSlab2RLLRLLRLRLLRLLRR⟩

def treeSlab2RLLRLLRLRLLRLL : Tree := .branch .h treeSlab2RLLRLLRLRLLRLLL treeSlab2RLLRLLRLRLLRLLR
theorem validSlab2RLLRLLRLRLLRLL : check treeSlab2RLLRLLRLRLLRLL ⟨500000000,562500000,625000000,687500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRLLL,validSlab2RLLRLLRLRLLRLLR⟩

def treeSlab2RLLRLLRLRLLRLR : Tree := .branch .h treeSlab2RLLRLLRLRLLRLRL treeSlab2RLLRLLRLRLLRLRR
theorem validSlab2RLLRLLRLRLLRLR : check treeSlab2RLLRLLRLRLLRLR ⟨562500000,625000000,625000000,687500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRLRL,validSlab2RLLRLLRLRLLRLRR⟩

def treeSlab2RLLRLLRLRLLRL : Tree := .branch .b treeSlab2RLLRLLRLRLLRLL treeSlab2RLLRLLRLRLLRLR
theorem validSlab2RLLRLLRLRLLRL : check treeSlab2RLLRLLRLRLLRL ⟨500000000,625000000,625000000,687500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRLL,validSlab2RLLRLLRLRLLRLR⟩

def treeSlab2RLLRLLRLRLLRRRR : Tree := .branch .a treeSlab2RLLRLLRLRLLRRRRL treeSlab2RLLRLLRLRLLRRRRR
theorem validSlab2RLLRLLRLRLLRRRR : check treeSlab2RLLRLLRLRLLRRRR ⟨562500000,625000000,656250000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRRRRL,validSlab2RLLRLLRLRLLRRRRR⟩

def treeSlab2RLLRLLRLRLLRRR : Tree := .branch .h treeSlab2RLLRLLRLRLLRRRL treeSlab2RLLRLLRLRLLRRRR
theorem validSlab2RLLRLLRLRLLRRR : check treeSlab2RLLRLLRLRLLRRR ⟨562500000,625000000,625000000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRRRL,validSlab2RLLRLLRLRLLRRRR⟩

def treeSlab2RLLRLLRLRLLRR : Tree := .branch .b treeSlab2RLLRLLRLRLLRRL treeSlab2RLLRLLRLRLLRRR
theorem validSlab2RLLRLLRLRLLRR : check treeSlab2RLLRLLRLRLLRR ⟨500000000,625000000,625000000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRRL,validSlab2RLLRLLRLRLLRRR⟩

def treeSlab2RLLRLLRLRLLR : Tree := .branch .j treeSlab2RLLRLLRLRLLRL treeSlab2RLLRLLRLRLLRR
theorem validSlab2RLLRLLRLRLLR : check treeSlab2RLLRLLRLRLLR ⟨500000000,625000000,625000000,687500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRL,validSlab2RLLRLLRLRLLRR⟩

def treeSlab2RLLRLLRLRLL : Tree := .branch .a treeSlab2RLLRLLRLRLLL treeSlab2RLLRLLRLRLLR
theorem validSlab2RLLRLLRLRLL : check treeSlab2RLLRLLRLRLL ⟨500000000,625000000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLL,validSlab2RLLRLLRLRLLR⟩

def treeSlab2RLLRLLRLRLRLLLL : Tree := .branch .a treeSlab2RLLRLLRLRLRLLLLL treeSlab2RLLRLLRLRLRLLLLR
theorem validSlab2RLLRLLRLRLRLLLL : check treeSlab2RLLRLLRLRLRLLLL ⟨500000000,562500000,687500000,718750000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLLLLL,validSlab2RLLRLLRLRLRLLLLR⟩

def treeSlab2RLLRLLRLRLRLLLR : Tree := .branch .a treeSlab2RLLRLLRLRLRLLLRL treeSlab2RLLRLLRLRLRLLLRR
theorem validSlab2RLLRLLRLRLRLLLR : check treeSlab2RLLRLLRLRLRLLLR ⟨500000000,562500000,718750000,750000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLLLRL,validSlab2RLLRLLRLRLRLLLRR⟩

def treeSlab2RLLRLLRLRLRLLL : Tree := .branch .h treeSlab2RLLRLLRLRLRLLLL treeSlab2RLLRLLRLRLRLLLR
theorem validSlab2RLLRLLRLRLRLLL : check treeSlab2RLLRLLRLRLRLLL ⟨500000000,562500000,687500000,750000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLLLL,validSlab2RLLRLLRLRLRLLLR⟩

def treeSlab2RLLRLLRLRLRLLR : Tree := .branch .h treeSlab2RLLRLLRLRLRLLRL treeSlab2RLLRLLRLRLRLLRR
theorem validSlab2RLLRLLRLRLRLLR : check treeSlab2RLLRLLRLRLRLLR ⟨562500000,625000000,687500000,750000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLLRL,validSlab2RLLRLLRLRLRLLRR⟩

def treeSlab2RLLRLLRLRLRLL : Tree := .branch .b treeSlab2RLLRLLRLRLRLLL treeSlab2RLLRLLRLRLRLLR
theorem validSlab2RLLRLLRLRLRLL : check treeSlab2RLLRLLRLRLRLL ⟨500000000,625000000,687500000,750000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLLL,validSlab2RLLRLLRLRLRLLR⟩

def treeSlab2RLLRLLRLRLRLRL : Tree := .branch .h treeSlab2RLLRLLRLRLRLRLL treeSlab2RLLRLLRLRLRLRLR
theorem validSlab2RLLRLLRLRLRLRL : check treeSlab2RLLRLLRLRLRLRL ⟨500000000,562500000,687500000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLRLL,validSlab2RLLRLLRLRLRLRLR⟩

def treeSlab2RLLRLLRLRLRLRRL : Tree := .branch .a treeSlab2RLLRLLRLRLRLRRLL treeSlab2RLLRLLRLRLRLRRLR
theorem validSlab2RLLRLLRLRLRLRRL : check treeSlab2RLLRLLRLRLRLRRL ⟨562500000,625000000,687500000,718750000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLRRLL,validSlab2RLLRLLRLRLRLRRLR⟩

def treeSlab2RLLRLLRLRLRLRRR : Tree := .branch .a treeSlab2RLLRLLRLRLRLRRRL treeSlab2RLLRLLRLRLRLRRRR
theorem validSlab2RLLRLLRLRLRLRRR : check treeSlab2RLLRLLRLRLRLRRR ⟨562500000,625000000,718750000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLRRRL,validSlab2RLLRLLRLRLRLRRRR⟩

def treeSlab2RLLRLLRLRLRLRR : Tree := .branch .h treeSlab2RLLRLLRLRLRLRRL treeSlab2RLLRLLRLRLRLRRR
theorem validSlab2RLLRLLRLRLRLRR : check treeSlab2RLLRLLRLRLRLRR ⟨562500000,625000000,687500000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLRRL,validSlab2RLLRLLRLRLRLRRR⟩

def treeSlab2RLLRLLRLRLRLR : Tree := .branch .b treeSlab2RLLRLLRLRLRLRL treeSlab2RLLRLLRLRLRLRR
theorem validSlab2RLLRLLRLRLRLR : check treeSlab2RLLRLLRLRLRLR ⟨500000000,625000000,687500000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLRL,validSlab2RLLRLLRLRLRLRR⟩

def treeSlab2RLLRLLRLRLRL : Tree := .branch .j treeSlab2RLLRLLRLRLRLL treeSlab2RLLRLLRLRLRLR
theorem validSlab2RLLRLLRLRLRL : check treeSlab2RLLRLLRLRLRL ⟨500000000,625000000,687500000,750000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLL,validSlab2RLLRLLRLRLRLR⟩

def treeSlab2RLLRLLRLRLRRLLL : Tree := .branch .a treeSlab2RLLRLLRLRLRRLLLL treeSlab2RLLRLLRLRLRRLLLR
theorem validSlab2RLLRLLRLRLRRLLL : check treeSlab2RLLRLLRLRLRRLLL ⟨500000000,562500000,687500000,718750000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRLLLL,validSlab2RLLRLLRLRLRRLLLR⟩

def treeSlab2RLLRLLRLRLRRLL : Tree := .branch .h treeSlab2RLLRLLRLRLRRLLL treeSlab2RLLRLLRLRLRRLLR
theorem validSlab2RLLRLLRLRLRRLL : check treeSlab2RLLRLLRLRLRRLL ⟨500000000,562500000,687500000,750000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRLLL,validSlab2RLLRLLRLRLRRLLR⟩

def treeSlab2RLLRLLRLRLRRLR : Tree := .branch .h treeSlab2RLLRLLRLRLRRLRL treeSlab2RLLRLLRLRLRRLRR
theorem validSlab2RLLRLLRLRLRRLR : check treeSlab2RLLRLLRLRLRRLR ⟨562500000,625000000,687500000,750000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRLRL,validSlab2RLLRLLRLRLRRLRR⟩

def treeSlab2RLLRLLRLRLRRL : Tree := .branch .b treeSlab2RLLRLLRLRLRRLL treeSlab2RLLRLLRLRLRRLR
theorem validSlab2RLLRLLRLRLRRL : check treeSlab2RLLRLLRLRLRRL ⟨500000000,625000000,687500000,750000000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRLL,validSlab2RLLRLLRLRLRRLR⟩

def treeSlab2RLLRLLRLRLRRRL : Tree := .branch .h treeSlab2RLLRLLRLRLRRRLL treeSlab2RLLRLLRLRLRRRLR
theorem validSlab2RLLRLLRLRLRRRL : check treeSlab2RLLRLLRLRLRRRL ⟨500000000,562500000,687500000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRRLL,validSlab2RLLRLLRLRLRRRLR⟩

def treeSlab2RLLRLLRLRLRRRRL : Tree := .branch .a treeSlab2RLLRLLRLRLRRRRLL treeSlab2RLLRLLRLRLRRRRLR
theorem validSlab2RLLRLLRLRLRRRRL : check treeSlab2RLLRLLRLRLRRRRL ⟨562500000,625000000,687500000,718750000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRRRLL,validSlab2RLLRLLRLRLRRRRLR⟩

def treeSlab2RLLRLLRLRLRRRRR : Tree := .branch .a treeSlab2RLLRLLRLRLRRRRRL treeSlab2RLLRLLRLRLRRRRRR
theorem validSlab2RLLRLLRLRLRRRRR : check treeSlab2RLLRLLRLRLRRRRR ⟨562500000,625000000,718750000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRRRRL,validSlab2RLLRLLRLRLRRRRRR⟩

def treeSlab2RLLRLLRLRLRRRR : Tree := .branch .h treeSlab2RLLRLLRLRLRRRRL treeSlab2RLLRLLRLRLRRRRR
theorem validSlab2RLLRLLRLRLRRRR : check treeSlab2RLLRLLRLRLRRRR ⟨562500000,625000000,687500000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRRRL,validSlab2RLLRLLRLRLRRRRR⟩

def treeSlab2RLLRLLRLRLRRR : Tree := .branch .b treeSlab2RLLRLLRLRLRRRL treeSlab2RLLRLLRLRLRRRR
theorem validSlab2RLLRLLRLRLRRR : check treeSlab2RLLRLLRLRLRRR ⟨500000000,625000000,687500000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRRL,validSlab2RLLRLLRLRLRRRR⟩

def treeSlab2RLLRLLRLRLRR : Tree := .branch .j treeSlab2RLLRLLRLRLRRL treeSlab2RLLRLLRLRLRRR
theorem validSlab2RLLRLLRLRLRR : check treeSlab2RLLRLLRLRLRR ⟨500000000,625000000,687500000,750000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRL,validSlab2RLLRLLRLRLRRR⟩

def treeSlab2RLLRLLRLRLR : Tree := .branch .a treeSlab2RLLRLLRLRLRL treeSlab2RLLRLLRLRLRR
theorem validSlab2RLLRLLRLRLR : check treeSlab2RLLRLLRLRLR ⟨500000000,625000000,687500000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRL,validSlab2RLLRLLRLRLRR⟩

def treeSlab2RLLRLLRLRL : Tree := .branch .h treeSlab2RLLRLLRLRLL treeSlab2RLLRLLRLRLR
theorem validSlab2RLLRLLRLRL : check treeSlab2RLLRLLRLRL ⟨500000000,625000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLL,validSlab2RLLRLLRLRLR⟩

def treeSlab2RLLRLLRLRRLLRLL : Tree := .branch .a treeSlab2RLLRLLRLRRLLRLLL treeSlab2RLLRLLRLRRLLRLLR
theorem validSlab2RLLRLLRLRRLLRLL : check treeSlab2RLLRLLRLRRLLRLL ⟨625000000,687500000,625000000,656250000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLRLLL,validSlab2RLLRLLRLRRLLRLLR⟩

def treeSlab2RLLRLLRLRRLLRLR : Tree := .branch .a treeSlab2RLLRLLRLRRLLRLRL treeSlab2RLLRLLRLRRLLRLRR
theorem validSlab2RLLRLLRLRRLLRLR : check treeSlab2RLLRLLRLRRLLRLR ⟨625000000,687500000,656250000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLRLRL,validSlab2RLLRLLRLRRLLRLRR⟩

def treeSlab2RLLRLLRLRRLLRL : Tree := .branch .h treeSlab2RLLRLLRLRRLLRLL treeSlab2RLLRLLRLRRLLRLR
theorem validSlab2RLLRLLRLRRLLRL : check treeSlab2RLLRLLRLRRLLRL ⟨625000000,687500000,625000000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLRLL,validSlab2RLLRLLRLRRLLRLR⟩

def treeSlab2RLLRLLRLRRLLRR : Tree := .branch .h treeSlab2RLLRLLRLRRLLRRL treeSlab2RLLRLLRLRRLLRRR
theorem validSlab2RLLRLLRLRRLLRR : check treeSlab2RLLRLLRLRRLLRR ⟨687500000,750000000,625000000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLRRL,validSlab2RLLRLLRLRRLLRRR⟩

def treeSlab2RLLRLLRLRRLLR : Tree := .branch .b treeSlab2RLLRLLRLRRLLRL treeSlab2RLLRLLRLRRLLRR
theorem validSlab2RLLRLLRLRRLLR : check treeSlab2RLLRLLRLRRLLR ⟨625000000,750000000,625000000,687500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLRL,validSlab2RLLRLLRLRRLLRR⟩

def treeSlab2RLLRLLRLRRLL : Tree := .branch .j treeSlab2RLLRLLRLRRLLL treeSlab2RLLRLLRLRRLLR
theorem validSlab2RLLRLLRLRRLL : check treeSlab2RLLRLLRLRRLL ⟨625000000,750000000,625000000,687500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLL,validSlab2RLLRLLRLRRLLR⟩

def treeSlab2RLLRLLRLRRLRRLL : Tree := .branch .a treeSlab2RLLRLLRLRRLRRLLL treeSlab2RLLRLLRLRRLRRLLR
theorem validSlab2RLLRLLRLRRLRRLL : check treeSlab2RLLRLLRLRRLRRLL ⟨625000000,687500000,625000000,656250000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRRLLL,validSlab2RLLRLLRLRRLRRLLR⟩

def treeSlab2RLLRLLRLRRLRRLR : Tree := .branch .a treeSlab2RLLRLLRLRRLRRLRL treeSlab2RLLRLLRLRRLRRLRR
theorem validSlab2RLLRLLRLRRLRRLR : check treeSlab2RLLRLLRLRRLRRLR ⟨625000000,687500000,656250000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRRLRL,validSlab2RLLRLLRLRRLRRLRR⟩

def treeSlab2RLLRLLRLRRLRRL : Tree := .branch .h treeSlab2RLLRLLRLRRLRRLL treeSlab2RLLRLLRLRRLRRLR
theorem validSlab2RLLRLLRLRRLRRL : check treeSlab2RLLRLLRLRRLRRL ⟨625000000,687500000,625000000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRRLL,validSlab2RLLRLLRLRRLRRLR⟩

def treeSlab2RLLRLLRLRRLRRR : Tree := .branch .h treeSlab2RLLRLLRLRRLRRRL treeSlab2RLLRLLRLRRLRRRR
theorem validSlab2RLLRLLRLRRLRRR : check treeSlab2RLLRLLRLRRLRRR ⟨687500000,750000000,625000000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRRRL,validSlab2RLLRLLRLRRLRRRR⟩

def treeSlab2RLLRLLRLRRLRR : Tree := .branch .b treeSlab2RLLRLLRLRRLRRL treeSlab2RLLRLLRLRRLRRR
theorem validSlab2RLLRLLRLRRLRR : check treeSlab2RLLRLLRLRRLRR ⟨625000000,750000000,625000000,687500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRRL,validSlab2RLLRLLRLRRLRRR⟩

def treeSlab2RLLRLLRLRRLR : Tree := .branch .j treeSlab2RLLRLLRLRRLRL treeSlab2RLLRLLRLRRLRR
theorem validSlab2RLLRLLRLRRLR : check treeSlab2RLLRLLRLRRLR ⟨625000000,750000000,625000000,687500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRL,validSlab2RLLRLLRLRRLRR⟩

def treeSlab2RLLRLLRLRRL : Tree := .branch .a treeSlab2RLLRLLRLRRLL treeSlab2RLLRLLRLRRLR
theorem validSlab2RLLRLLRLRRL : check treeSlab2RLLRLLRLRRL ⟨625000000,750000000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLL,validSlab2RLLRLLRLRRLR⟩

def treeSlab2RLLRLLRLRRRLRLL : Tree := .branch .a treeSlab2RLLRLLRLRRRLRLLL treeSlab2RLLRLLRLRRRLRLLR
theorem validSlab2RLLRLLRLRRRLRLL : check treeSlab2RLLRLLRLRRRLRLL ⟨625000000,687500000,687500000,718750000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRLLL,validSlab2RLLRLLRLRRRLRLLR⟩

def treeSlab2RLLRLLRLRRRLRLRR : Tree := .branch .j treeSlab2RLLRLLRLRRRLRLRRL treeSlab2RLLRLLRLRRRLRLRRR
theorem validSlab2RLLRLLRLRRRLRLRR : check treeSlab2RLLRLLRLRRRLRLRR ⟨625000000,687500000,718750000,750000000,281250000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRLRRL,validSlab2RLLRLLRLRRRLRLRRR⟩

def treeSlab2RLLRLLRLRRRLRLR : Tree := .branch .a treeSlab2RLLRLLRLRRRLRLRL treeSlab2RLLRLLRLRRRLRLRR
theorem validSlab2RLLRLLRLRRRLRLR : check treeSlab2RLLRLLRLRRRLRLR ⟨625000000,687500000,718750000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRLRL,validSlab2RLLRLLRLRRRLRLRR⟩

def treeSlab2RLLRLLRLRRRLRL : Tree := .branch .h treeSlab2RLLRLLRLRRRLRLL treeSlab2RLLRLLRLRRRLRLR
theorem validSlab2RLLRLLRLRRRLRL : check treeSlab2RLLRLLRLRRRLRL ⟨625000000,687500000,687500000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRLL,validSlab2RLLRLLRLRRRLRLR⟩

def treeSlab2RLLRLLRLRRRLRRR : Tree := .branch .a treeSlab2RLLRLLRLRRRLRRRL treeSlab2RLLRLLRLRRRLRRRR
theorem validSlab2RLLRLLRLRRRLRRR : check treeSlab2RLLRLLRLRRRLRRR ⟨687500000,750000000,718750000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRRRL,validSlab2RLLRLLRLRRRLRRRR⟩

def treeSlab2RLLRLLRLRRRLRR : Tree := .branch .h treeSlab2RLLRLLRLRRRLRRL treeSlab2RLLRLLRLRRRLRRR
theorem validSlab2RLLRLLRLRRRLRR : check treeSlab2RLLRLLRLRRRLRR ⟨687500000,750000000,687500000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRRL,validSlab2RLLRLLRLRRRLRRR⟩

def treeSlab2RLLRLLRLRRRLR : Tree := .branch .b treeSlab2RLLRLLRLRRRLRL treeSlab2RLLRLLRLRRRLRR
theorem validSlab2RLLRLLRLRRRLR : check treeSlab2RLLRLLRLRRRLR ⟨625000000,750000000,687500000,750000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLRL,validSlab2RLLRLLRLRRRLRR⟩

def treeSlab2RLLRLLRLRRRL : Tree := .branch .j treeSlab2RLLRLLRLRRRLL treeSlab2RLLRLLRLRRRLR
theorem validSlab2RLLRLLRLRRRL : check treeSlab2RLLRLLRLRRRL ⟨625000000,750000000,687500000,750000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLL,validSlab2RLLRLLRLRRRLR⟩

def treeSlab2RLLRLLRLRRRRRLL : Tree := .branch .a treeSlab2RLLRLLRLRRRRRLLL treeSlab2RLLRLLRLRRRRRLLR
theorem validSlab2RLLRLLRLRRRRRLL : check treeSlab2RLLRLLRLRRRRRLL ⟨625000000,687500000,687500000,718750000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRRRLLL,validSlab2RLLRLLRLRRRRRLLR⟩

def treeSlab2RLLRLLRLRRRRRLR : Tree := .branch .a treeSlab2RLLRLLRLRRRRRLRL treeSlab2RLLRLLRLRRRRRLRR
theorem validSlab2RLLRLLRLRRRRRLR : check treeSlab2RLLRLLRLRRRRRLR ⟨625000000,687500000,718750000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRRRLRL,validSlab2RLLRLLRLRRRRRLRR⟩

def treeSlab2RLLRLLRLRRRRRL : Tree := .branch .h treeSlab2RLLRLLRLRRRRRLL treeSlab2RLLRLLRLRRRRRLR
theorem validSlab2RLLRLLRLRRRRRL : check treeSlab2RLLRLLRLRRRRRL ⟨625000000,687500000,687500000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRRRLL,validSlab2RLLRLLRLRRRRRLR⟩

def treeSlab2RLLRLLRLRRRRRR : Tree := .branch .h treeSlab2RLLRLLRLRRRRRRL treeSlab2RLLRLLRLRRRRRRR
theorem validSlab2RLLRLLRLRRRRRR : check treeSlab2RLLRLLRLRRRRRR ⟨687500000,750000000,687500000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRRRRL,validSlab2RLLRLLRLRRRRRRR⟩

def treeSlab2RLLRLLRLRRRRR : Tree := .branch .b treeSlab2RLLRLLRLRRRRRL treeSlab2RLLRLLRLRRRRRR
theorem validSlab2RLLRLLRLRRRRR : check treeSlab2RLLRLLRLRRRRR ⟨625000000,750000000,687500000,750000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRRRL,validSlab2RLLRLLRLRRRRRR⟩

def treeSlab2RLLRLLRLRRRR : Tree := .branch .j treeSlab2RLLRLLRLRRRRL treeSlab2RLLRLLRLRRRRR
theorem validSlab2RLLRLLRLRRRR : check treeSlab2RLLRLLRLRRRR ⟨625000000,750000000,687500000,750000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRRL,validSlab2RLLRLLRLRRRRR⟩

def treeSlab2RLLRLLRLRRR : Tree := .branch .a treeSlab2RLLRLLRLRRRL treeSlab2RLLRLLRLRRRR
theorem validSlab2RLLRLLRLRRR : check treeSlab2RLLRLLRLRRR ⟨625000000,750000000,687500000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRL,validSlab2RLLRLLRLRRRR⟩

def treeSlab2RLLRLLRLRR : Tree := .branch .h treeSlab2RLLRLLRLRRL treeSlab2RLLRLLRLRRR
theorem validSlab2RLLRLLRLRR : check treeSlab2RLLRLLRLRR ⟨625000000,750000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRL,validSlab2RLLRLLRLRRR⟩

def treeSlab2RLLRLLRLR : Tree := .branch .b treeSlab2RLLRLLRLRL treeSlab2RLLRLLRLRR
theorem validSlab2RLLRLLRLR : check treeSlab2RLLRLLRLR ⟨500000000,750000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRL,validSlab2RLLRLLRLRR⟩

def treeSlab2RLLRLLRL : Tree := .branch .j treeSlab2RLLRLLRLL treeSlab2RLLRLLRLR
theorem validSlab2RLLRLLRL : check treeSlab2RLLRLLRL ⟨500000000,750000000,625000000,750000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLL,validSlab2RLLRLLRLR⟩

def treeSlab2RLLRLLRRLL : Tree := .branch .h treeSlab2RLLRLLRRLLL treeSlab2RLLRLLRRLLR
theorem validSlab2RLLRLLRRLL : check treeSlab2RLLRLLRRLL ⟨500000000,625000000,625000000,750000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRLLL,validSlab2RLLRLLRRLLR⟩

def treeSlab2RLLRLLRRL : Tree := .branch .b treeSlab2RLLRLLRRLL treeSlab2RLLRLLRRLR
theorem validSlab2RLLRLLRRL : check treeSlab2RLLRLLRRL ⟨500000000,750000000,625000000,750000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRLL,validSlab2RLLRLLRRLR⟩

def treeSlab2RLLRLLRRRLLLLL : Tree := .branch .h treeSlab2RLLRLLRRRLLLLLL treeSlab2RLLRLLRRRLLLLLR
theorem validSlab2RLLRLLRRRLLLLL : check treeSlab2RLLRLLRRRLLLLL ⟨500000000,562500000,625000000,687500000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLLLLL,validSlab2RLLRLLRRRLLLLLR⟩

def treeSlab2RLLRLLRRRLLLL : Tree := .branch .b treeSlab2RLLRLLRRRLLLLL treeSlab2RLLRLLRRRLLLLR
theorem validSlab2RLLRLLRRRLLLL : check treeSlab2RLLRLLRRRLLLL ⟨500000000,625000000,625000000,687500000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLLLL,validSlab2RLLRLLRRRLLLLR⟩

def treeSlab2RLLRLLRRRLLLR : Tree := .branch .b treeSlab2RLLRLLRRRLLLRL treeSlab2RLLRLLRRRLLLRR
theorem validSlab2RLLRLLRRRLLLR : check treeSlab2RLLRLLRRRLLLR ⟨500000000,625000000,625000000,687500000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLLRL,validSlab2RLLRLLRRRLLLRR⟩

def treeSlab2RLLRLLRRRLLL : Tree := .branch .j treeSlab2RLLRLLRRRLLLL treeSlab2RLLRLLRRRLLLR
theorem validSlab2RLLRLLRRRLLL : check treeSlab2RLLRLLRRRLLL ⟨500000000,625000000,625000000,687500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLLL,validSlab2RLLRLLRRRLLLR⟩

def treeSlab2RLLRLLRRRLLR : Tree := .branch .j treeSlab2RLLRLLRRRLLRL treeSlab2RLLRLLRRRLLRR
theorem validSlab2RLLRLLRRRLLR : check treeSlab2RLLRLLRRRLLR ⟨500000000,625000000,625000000,687500000,437500000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLRL,validSlab2RLLRLLRRRLLRR⟩

def treeSlab2RLLRLLRRRLL : Tree := .branch .a treeSlab2RLLRLLRRRLLL treeSlab2RLLRLLRRRLLR
theorem validSlab2RLLRLLRRRLL : check treeSlab2RLLRLLRRRLL ⟨500000000,625000000,625000000,687500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLL,validSlab2RLLRLLRRRLLR⟩

def treeSlab2RLLRLLRRRLRLL : Tree := .branch .b treeSlab2RLLRLLRRRLRLLL treeSlab2RLLRLLRRRLRLLR
theorem validSlab2RLLRLLRRRLRLL : check treeSlab2RLLRLLRRRLRLL ⟨500000000,625000000,687500000,750000000,375000000,437500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRLLL,validSlab2RLLRLLRRRLRLLR⟩

def treeSlab2RLLRLLRRRLRLRR : Tree := .branch .h treeSlab2RLLRLLRRRLRLRRL treeSlab2RLLRLLRRRLRLRRR
theorem validSlab2RLLRLLRRRLRLRR : check treeSlab2RLLRLLRRRLRLRR ⟨562500000,625000000,687500000,750000000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRLRRL,validSlab2RLLRLLRRRLRLRRR⟩

def treeSlab2RLLRLLRRRLRLR : Tree := .branch .b treeSlab2RLLRLLRRRLRLRL treeSlab2RLLRLLRRRLRLRR
theorem validSlab2RLLRLLRRRLRLR : check treeSlab2RLLRLLRRRLRLR ⟨500000000,625000000,687500000,750000000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRLRL,validSlab2RLLRLLRRRLRLRR⟩

def treeSlab2RLLRLLRRRLRL : Tree := .branch .j treeSlab2RLLRLLRRRLRLL treeSlab2RLLRLLRRRLRLR
theorem validSlab2RLLRLLRRRLRL : check treeSlab2RLLRLLRRRLRL ⟨500000000,625000000,687500000,750000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRLL,validSlab2RLLRLLRRRLRLR⟩

def treeSlab2RLLRLLRRRLR : Tree := .branch .a treeSlab2RLLRLLRRRLRL treeSlab2RLLRLLRRRLRR
theorem validSlab2RLLRLLRRRLR : check treeSlab2RLLRLLRRRLR ⟨500000000,625000000,687500000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRL,validSlab2RLLRLLRRRLRR⟩

def treeSlab2RLLRLLRRRL : Tree := .branch .h treeSlab2RLLRLLRRRLL treeSlab2RLLRLLRRRLR
theorem validSlab2RLLRLLRRRL : check treeSlab2RLLRLLRRRL ⟨500000000,625000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLL,validSlab2RLLRLLRRRLR⟩

def treeSlab2RLLRLLRRRRLLR : Tree := .branch .b treeSlab2RLLRLLRRRRLLRL treeSlab2RLLRLLRRRRLLRR
theorem validSlab2RLLRLLRRRRLLR : check treeSlab2RLLRLLRRRRLLR ⟨625000000,750000000,625000000,687500000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRLLRL,validSlab2RLLRLLRRRRLLRR⟩

def treeSlab2RLLRLLRRRRLL : Tree := .branch .j treeSlab2RLLRLLRRRRLLL treeSlab2RLLRLLRRRRLLR
theorem validSlab2RLLRLLRRRRLL : check treeSlab2RLLRLLRRRRLL ⟨625000000,750000000,625000000,687500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRLLL,validSlab2RLLRLLRRRRLLR⟩

def treeSlab2RLLRLLRRRRL : Tree := .branch .a treeSlab2RLLRLLRRRRLL treeSlab2RLLRLLRRRRLR
theorem validSlab2RLLRLLRRRRL : check treeSlab2RLLRLLRRRRL ⟨625000000,750000000,625000000,687500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRLL,validSlab2RLLRLLRRRRLR⟩

def treeSlab2RLLRLLRRRRRLRL : Tree := .branch .h treeSlab2RLLRLLRRRRRLRLL treeSlab2RLLRLLRRRRRLRLR
theorem validSlab2RLLRLLRRRRRLRL : check treeSlab2RLLRLLRRRRRLRL ⟨625000000,687500000,687500000,750000000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRRLRLL,validSlab2RLLRLLRRRRRLRLR⟩

def treeSlab2RLLRLLRRRRRLR : Tree := .branch .b treeSlab2RLLRLLRRRRRLRL treeSlab2RLLRLLRRRRRLRR
theorem validSlab2RLLRLLRRRRRLR : check treeSlab2RLLRLLRRRRRLR ⟨625000000,750000000,687500000,750000000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRRLRL,validSlab2RLLRLLRRRRRLRR⟩

def treeSlab2RLLRLLRRRRRL : Tree := .branch .j treeSlab2RLLRLLRRRRRLL treeSlab2RLLRLLRRRRRLR
theorem validSlab2RLLRLLRRRRRL : check treeSlab2RLLRLLRRRRRL ⟨625000000,750000000,687500000,750000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRRLL,validSlab2RLLRLLRRRRRLR⟩

def treeSlab2RLLRLLRRRRR : Tree := .branch .a treeSlab2RLLRLLRRRRRL treeSlab2RLLRLLRRRRRR
theorem validSlab2RLLRLLRRRRR : check treeSlab2RLLRLLRRRRR ⟨625000000,750000000,687500000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRRL,validSlab2RLLRLLRRRRRR⟩

def treeSlab2RLLRLLRRRR : Tree := .branch .h treeSlab2RLLRLLRRRRL treeSlab2RLLRLLRRRRR
theorem validSlab2RLLRLLRRRR : check treeSlab2RLLRLLRRRR ⟨625000000,750000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRL,validSlab2RLLRLLRRRRR⟩

def treeSlab2RLLRLLRRR : Tree := .branch .b treeSlab2RLLRLLRRRL treeSlab2RLLRLLRRRR
theorem validSlab2RLLRLLRRR : check treeSlab2RLLRLLRRR ⟨500000000,750000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRL,validSlab2RLLRLLRRRR⟩

def treeSlab2RLLRLLRR : Tree := .branch .j treeSlab2RLLRLLRRL treeSlab2RLLRLLRRR
theorem validSlab2RLLRLLRR : check treeSlab2RLLRLLRR ⟨500000000,750000000,625000000,750000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRL,validSlab2RLLRLLRRR⟩

def treeSlab2RLLRLLR : Tree := .branch .a treeSlab2RLLRLLRL treeSlab2RLLRLLRR
theorem validSlab2RLLRLLR : check treeSlab2RLLRLLR ⟨500000000,750000000,625000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRL,validSlab2RLLRLLRR⟩

def treeSlab2RLLRLL : Tree := .branch .h treeSlab2RLLRLLL treeSlab2RLLRLLR
theorem validSlab2RLLRLL : check treeSlab2RLLRLL ⟨500000000,750000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLL,validSlab2RLLRLLR⟩

def treeSlab2RLLRLRLLRLL : Tree := .branch .a treeSlab2RLLRLRLLRLLL treeSlab2RLLRLRLLRLLR
theorem validSlab2RLLRLRLLRLL : check treeSlab2RLLRLRLLRLL ⟨750000000,875000000,500000000,562500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLRLLL,validSlab2RLLRLRLLRLLR⟩

def treeSlab2RLLRLRLLRLR : Tree := .branch .a treeSlab2RLLRLRLLRLRL treeSlab2RLLRLRLLRLRR
theorem validSlab2RLLRLRLLRLR : check treeSlab2RLLRLRLLRLR ⟨750000000,875000000,562500000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLRLRL,validSlab2RLLRLRLLRLRR⟩

def treeSlab2RLLRLRLLRL : Tree := .branch .h treeSlab2RLLRLRLLRLL treeSlab2RLLRLRLLRLR
theorem validSlab2RLLRLRLLRL : check treeSlab2RLLRLRLLRL ⟨750000000,875000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLRLL,validSlab2RLLRLRLLRLR⟩

def treeSlab2RLLRLRLLR : Tree := .branch .b treeSlab2RLLRLRLLRL treeSlab2RLLRLRLLRR
theorem validSlab2RLLRLRLLR : check treeSlab2RLLRLRLLR ⟨750000000,1000000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLRL,validSlab2RLLRLRLLRR⟩

def treeSlab2RLLRLRLL : Tree := .branch .j treeSlab2RLLRLRLLL treeSlab2RLLRLRLLR
theorem validSlab2RLLRLRLL : check treeSlab2RLLRLRLL ⟨750000000,1000000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLL,validSlab2RLLRLRLLR⟩

def treeSlab2RLLRLRLRRL : Tree := .branch .h treeSlab2RLLRLRLRRLL treeSlab2RLLRLRLRRLR
theorem validSlab2RLLRLRLRRL : check treeSlab2RLLRLRLRRL ⟨750000000,875000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLRRLL,validSlab2RLLRLRLRRLR⟩

def treeSlab2RLLRLRLRR : Tree := .branch .b treeSlab2RLLRLRLRRL treeSlab2RLLRLRLRRR
theorem validSlab2RLLRLRLRR : check treeSlab2RLLRLRLRR ⟨750000000,1000000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLRRL,validSlab2RLLRLRLRRR⟩

def treeSlab2RLLRLRLR : Tree := .branch .j treeSlab2RLLRLRLRL treeSlab2RLLRLRLRR
theorem validSlab2RLLRLRLR : check treeSlab2RLLRLRLR ⟨750000000,1000000000,500000000,625000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLRL,validSlab2RLLRLRLRR⟩

def treeSlab2RLLRLRL : Tree := .branch .a treeSlab2RLLRLRLL treeSlab2RLLRLRLR
theorem validSlab2RLLRLRL : check treeSlab2RLLRLRL ⟨750000000,1000000000,500000000,625000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLL,validSlab2RLLRLRLR⟩

def treeSlab2RLLRLRRLRLL : Tree := .branch .a treeSlab2RLLRLRRLRLLL treeSlab2RLLRLRRLRLLR
theorem validSlab2RLLRLRRLRLL : check treeSlab2RLLRLRRLRLL ⟨750000000,875000000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLRLLL,validSlab2RLLRLRRLRLLR⟩

def treeSlab2RLLRLRRLRLR : Tree := .branch .a treeSlab2RLLRLRRLRLRL treeSlab2RLLRLRRLRLRR
theorem validSlab2RLLRLRRLRLR : check treeSlab2RLLRLRRLRLR ⟨750000000,875000000,687500000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLRLRL,validSlab2RLLRLRRLRLRR⟩

def treeSlab2RLLRLRRLRL : Tree := .branch .h treeSlab2RLLRLRRLRLL treeSlab2RLLRLRRLRLR
theorem validSlab2RLLRLRRLRL : check treeSlab2RLLRLRRLRL ⟨750000000,875000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLRLL,validSlab2RLLRLRRLRLR⟩

def treeSlab2RLLRLRRLR : Tree := .branch .b treeSlab2RLLRLRRLRL treeSlab2RLLRLRRLRR
theorem validSlab2RLLRLRRLR : check treeSlab2RLLRLRRLR ⟨750000000,1000000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLRL,validSlab2RLLRLRRLRR⟩

def treeSlab2RLLRLRRL : Tree := .branch .j treeSlab2RLLRLRRLL treeSlab2RLLRLRRLR
theorem validSlab2RLLRLRRL : check treeSlab2RLLRLRRL ⟨750000000,1000000000,625000000,750000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLL,validSlab2RLLRLRRLR⟩

def treeSlab2RLLRLRRRRL : Tree := .branch .h treeSlab2RLLRLRRRRLL treeSlab2RLLRLRRRRLR
theorem validSlab2RLLRLRRRRL : check treeSlab2RLLRLRRRRL ⟨750000000,875000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRRRLL,validSlab2RLLRLRRRRLR⟩

def treeSlab2RLLRLRRRR : Tree := .branch .b treeSlab2RLLRLRRRRL treeSlab2RLLRLRRRRR
theorem validSlab2RLLRLRRRR : check treeSlab2RLLRLRRRR ⟨750000000,1000000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRRRL,validSlab2RLLRLRRRRR⟩

def treeSlab2RLLRLRRR : Tree := .branch .j treeSlab2RLLRLRRRL treeSlab2RLLRLRRRR
theorem validSlab2RLLRLRRR : check treeSlab2RLLRLRRR ⟨750000000,1000000000,625000000,750000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRRL,validSlab2RLLRLRRRR⟩

def treeSlab2RLLRLRR : Tree := .branch .a treeSlab2RLLRLRRL treeSlab2RLLRLRRR
theorem validSlab2RLLRLRR : check treeSlab2RLLRLRR ⟨750000000,1000000000,625000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRL,validSlab2RLLRLRRR⟩

def treeSlab2RLLRLR : Tree := .branch .h treeSlab2RLLRLRL treeSlab2RLLRLRR
theorem validSlab2RLLRLR : check treeSlab2RLLRLR ⟨750000000,1000000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRL,validSlab2RLLRLRR⟩

def treeSlab2RLLRL : Tree := .branch .b treeSlab2RLLRLL treeSlab2RLLRLR
theorem validSlab2RLLRL : check treeSlab2RLLRL ⟨500000000,1000000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLL,validSlab2RLLRLR⟩

def treeSlab2RLLRRLLLR : Tree := .branch .h treeSlab2RLLRRLLLRL treeSlab2RLLRRLLLRR
theorem validSlab2RLLRRLLLR : check treeSlab2RLLRRLLLR ⟨625000000,750000000,500000000,625000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLLLRL,validSlab2RLLRRLLLRR⟩

def treeSlab2RLLRRLLL : Tree := .branch .b treeSlab2RLLRRLLLL treeSlab2RLLRRLLLR
theorem validSlab2RLLRRLLL : check treeSlab2RLLRRLLL ⟨500000000,750000000,500000000,625000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLLLL,validSlab2RLLRRLLLR⟩

def treeSlab2RLLRRLL : Tree := .branch .a treeSlab2RLLRRLLL treeSlab2RLLRRLLR
theorem validSlab2RLLRRLL : check treeSlab2RLLRRLL ⟨500000000,750000000,500000000,625000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLLL,validSlab2RLLRRLLR⟩

def treeSlab2RLLRRLRLRL : Tree := .branch .a treeSlab2RLLRRLRLRLL treeSlab2RLLRRLRLRLR
theorem validSlab2RLLRRLRLRL : check treeSlab2RLLRRLRLRL ⟨625000000,750000000,625000000,687500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRLL,validSlab2RLLRRLRLRLR⟩

def treeSlab2RLLRRLRLRRL : Tree := .branch .b treeSlab2RLLRRLRLRRLL treeSlab2RLLRRLRLRRLR
theorem validSlab2RLLRRLRLRRL : check treeSlab2RLLRRLRLRRL ⟨625000000,750000000,687500000,750000000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRRLL,validSlab2RLLRRLRLRRLR⟩

def treeSlab2RLLRRLRLRRRL : Tree := .branch .b treeSlab2RLLRRLRLRRRLL treeSlab2RLLRRLRLRRRLR
theorem validSlab2RLLRRLRLRRRL : check treeSlab2RLLRRLRLRRRL ⟨625000000,750000000,687500000,750000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRRRLL,validSlab2RLLRRLRLRRRLR⟩

def treeSlab2RLLRRLRLRRR : Tree := .branch .j treeSlab2RLLRRLRLRRRL treeSlab2RLLRRLRLRRRR
theorem validSlab2RLLRRLRLRRR : check treeSlab2RLLRRLRLRRR ⟨625000000,750000000,687500000,750000000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRRRL,validSlab2RLLRRLRLRRRR⟩

def treeSlab2RLLRRLRLRR : Tree := .branch .a treeSlab2RLLRRLRLRRL treeSlab2RLLRRLRLRRR
theorem validSlab2RLLRRLRLRR : check treeSlab2RLLRRLRLRR ⟨625000000,750000000,687500000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRRL,validSlab2RLLRRLRLRRR⟩

def treeSlab2RLLRRLRLR : Tree := .branch .h treeSlab2RLLRRLRLRL treeSlab2RLLRRLRLRR
theorem validSlab2RLLRRLRLR : check treeSlab2RLLRRLRLR ⟨625000000,750000000,625000000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRL,validSlab2RLLRRLRLRR⟩

def treeSlab2RLLRRLRL : Tree := .branch .b treeSlab2RLLRRLRLL treeSlab2RLLRRLRLR
theorem validSlab2RLLRRLRL : check treeSlab2RLLRRLRL ⟨500000000,750000000,625000000,750000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLL,validSlab2RLLRRLRLR⟩

def treeSlab2RLLRRLRRLR : Tree := .branch .h treeSlab2RLLRRLRRLRL treeSlab2RLLRRLRRLRR
theorem validSlab2RLLRRLRRLR : check treeSlab2RLLRRLRRLR ⟨625000000,750000000,625000000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRRLRL,validSlab2RLLRRLRRLRR⟩

def treeSlab2RLLRRLRRL : Tree := .branch .b treeSlab2RLLRRLRRLL treeSlab2RLLRRLRRLR
theorem validSlab2RLLRRLRRL : check treeSlab2RLLRRLRRL ⟨500000000,750000000,625000000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRRLL,validSlab2RLLRRLRRLR⟩

def treeSlab2RLLRRLRR : Tree := .branch .j treeSlab2RLLRRLRRL treeSlab2RLLRRLRRR
theorem validSlab2RLLRRLRR : check treeSlab2RLLRRLRR ⟨500000000,750000000,625000000,750000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRRL,validSlab2RLLRRLRRR⟩

def treeSlab2RLLRRLR : Tree := .branch .a treeSlab2RLLRRLRL treeSlab2RLLRRLRR
theorem validSlab2RLLRRLR : check treeSlab2RLLRRLR ⟨500000000,750000000,625000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRL,validSlab2RLLRRLRR⟩

def treeSlab2RLLRRL : Tree := .branch .h treeSlab2RLLRRLL treeSlab2RLLRRLR
theorem validSlab2RLLRRL : check treeSlab2RLLRRL ⟨500000000,750000000,500000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLL,validSlab2RLLRRLR⟩

def treeSlab2RLLRRRLLLL : Tree := .branch .a treeSlab2RLLRRRLLLLL treeSlab2RLLRRRLLLLR
theorem validSlab2RLLRRRLLLL : check treeSlab2RLLRRRLLLL ⟨750000000,875000000,500000000,562500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLLLL,validSlab2RLLRRRLLLLR⟩

def treeSlab2RLLRRRLLLR : Tree := .branch .a treeSlab2RLLRRRLLLRL treeSlab2RLLRRRLLLRR
theorem validSlab2RLLRRRLLLR : check treeSlab2RLLRRRLLLR ⟨750000000,875000000,562500000,625000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLLRL,validSlab2RLLRRRLLLRR⟩

def treeSlab2RLLRRRLLL : Tree := .branch .h treeSlab2RLLRRRLLLL treeSlab2RLLRRRLLLR
theorem validSlab2RLLRRRLLL : check treeSlab2RLLRRRLLL ⟨750000000,875000000,500000000,625000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLLL,validSlab2RLLRRRLLLR⟩

def treeSlab2RLLRRRLLR : Tree := .branch .h treeSlab2RLLRRRLLRL treeSlab2RLLRRRLLRR
theorem validSlab2RLLRRRLLR : check treeSlab2RLLRRRLLR ⟨875000000,1000000000,500000000,625000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLRL,validSlab2RLLRRRLLRR⟩

def treeSlab2RLLRRRLL : Tree := .branch .b treeSlab2RLLRRRLLL treeSlab2RLLRRRLLR
theorem validSlab2RLLRRRLL : check treeSlab2RLLRRRLL ⟨750000000,1000000000,500000000,625000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLL,validSlab2RLLRRRLLR⟩

def treeSlab2RLLRRRLRLL : Tree := .branch .h treeSlab2RLLRRRLRLLL treeSlab2RLLRRRLRLLR
theorem validSlab2RLLRRRLRLL : check treeSlab2RLLRRRLRLL ⟨750000000,875000000,500000000,625000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLRLLL,validSlab2RLLRRRLRLLR⟩

def treeSlab2RLLRRRLRL : Tree := .branch .b treeSlab2RLLRRRLRLL treeSlab2RLLRRRLRLR
theorem validSlab2RLLRRRLRL : check treeSlab2RLLRRRLRL ⟨750000000,1000000000,500000000,625000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLRLL,validSlab2RLLRRRLRLR⟩

def treeSlab2RLLRRRLR : Tree := .branch .j treeSlab2RLLRRRLRL treeSlab2RLLRRRLRR
theorem validSlab2RLLRRRLR : check treeSlab2RLLRRRLR ⟨750000000,1000000000,500000000,625000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLRL,validSlab2RLLRRRLRR⟩

def treeSlab2RLLRRRL : Tree := .branch .a treeSlab2RLLRRRLL treeSlab2RLLRRRLR
theorem validSlab2RLLRRRL : check treeSlab2RLLRRRL ⟨750000000,1000000000,500000000,625000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLL,validSlab2RLLRRRLR⟩

def treeSlab2RLLRRRRLLLL : Tree := .branch .b treeSlab2RLLRRRRLLLLL treeSlab2RLLRRRRLLLLR
theorem validSlab2RLLRRRRLLLL : check treeSlab2RLLRRRRLLLL ⟨750000000,875000000,625000000,687500000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLLLL,validSlab2RLLRRRRLLLLR⟩

def treeSlab2RLLRRRRLLLRL : Tree := .branch .b treeSlab2RLLRRRRLLLRLL treeSlab2RLLRRRRLLLRLR
theorem validSlab2RLLRRRRLLLRL : check treeSlab2RLLRRRRLLLRL ⟨750000000,875000000,625000000,687500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLLRLL,validSlab2RLLRRRRLLLRLR⟩

def treeSlab2RLLRRRRLLLR : Tree := .branch .j treeSlab2RLLRRRRLLLRL treeSlab2RLLRRRRLLLRR
theorem validSlab2RLLRRRRLLLR : check treeSlab2RLLRRRRLLLR ⟨750000000,875000000,625000000,687500000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLLRL,validSlab2RLLRRRRLLLRR⟩

def treeSlab2RLLRRRRLLL : Tree := .branch .a treeSlab2RLLRRRRLLLL treeSlab2RLLRRRRLLLR
theorem validSlab2RLLRRRRLLL : check treeSlab2RLLRRRRLLL ⟨750000000,875000000,625000000,687500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLLL,validSlab2RLLRRRRLLLR⟩

def treeSlab2RLLRRRRLLRL : Tree := .branch .b treeSlab2RLLRRRRLLRLL treeSlab2RLLRRRRLLRLR
theorem validSlab2RLLRRRRLLRL : check treeSlab2RLLRRRRLLRL ⟨750000000,875000000,687500000,750000000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLRLL,validSlab2RLLRRRRLLRLR⟩

def treeSlab2RLLRRRRLLRRLL : Tree := .branch .h treeSlab2RLLRRRRLLRRLLL treeSlab2RLLRRRRLLRRLLR
theorem validSlab2RLLRRRRLLRRLL : check treeSlab2RLLRRRRLLRRLL ⟨750000000,812500000,687500000,750000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLRRLLL,validSlab2RLLRRRRLLRRLLR⟩

def treeSlab2RLLRRRRLLRRL : Tree := .branch .b treeSlab2RLLRRRRLLRRLL treeSlab2RLLRRRRLLRRLR
theorem validSlab2RLLRRRRLLRRL : check treeSlab2RLLRRRRLLRRL ⟨750000000,875000000,687500000,750000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLRRLL,validSlab2RLLRRRRLLRRLR⟩

def treeSlab2RLLRRRRLLRR : Tree := .branch .j treeSlab2RLLRRRRLLRRL treeSlab2RLLRRRRLLRRR
theorem validSlab2RLLRRRRLLRR : check treeSlab2RLLRRRRLLRR ⟨750000000,875000000,687500000,750000000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLRRL,validSlab2RLLRRRRLLRRR⟩

def treeSlab2RLLRRRRLLR : Tree := .branch .a treeSlab2RLLRRRRLLRL treeSlab2RLLRRRRLLRR
theorem validSlab2RLLRRRRLLR : check treeSlab2RLLRRRRLLR ⟨750000000,875000000,687500000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLRL,validSlab2RLLRRRRLLRR⟩

def treeSlab2RLLRRRRLL : Tree := .branch .h treeSlab2RLLRRRRLLL treeSlab2RLLRRRRLLR
theorem validSlab2RLLRRRRLL : check treeSlab2RLLRRRRLL ⟨750000000,875000000,625000000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLL,validSlab2RLLRRRRLLR⟩

def treeSlab2RLLRRRRLR : Tree := .branch .h treeSlab2RLLRRRRLRL treeSlab2RLLRRRRLRR
theorem validSlab2RLLRRRRLR : check treeSlab2RLLRRRRLR ⟨875000000,1000000000,625000000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLRL,validSlab2RLLRRRRLRR⟩

def treeSlab2RLLRRRRL : Tree := .branch .b treeSlab2RLLRRRRLL treeSlab2RLLRRRRLR
theorem validSlab2RLLRRRRL : check treeSlab2RLLRRRRL ⟨750000000,1000000000,625000000,750000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLL,validSlab2RLLRRRRLR⟩

def treeSlab2RLLRRRRRLLL : Tree := .branch .a treeSlab2RLLRRRRRLLLL treeSlab2RLLRRRRRLLLR
theorem validSlab2RLLRRRRRLLL : check treeSlab2RLLRRRRRLLL ⟨750000000,875000000,625000000,687500000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRRLLLL,validSlab2RLLRRRRRLLLR⟩

def treeSlab2RLLRRRRRLLR : Tree := .branch .a treeSlab2RLLRRRRRLLRL treeSlab2RLLRRRRRLLRR
theorem validSlab2RLLRRRRRLLR : check treeSlab2RLLRRRRRLLR ⟨750000000,875000000,687500000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRRLLRL,validSlab2RLLRRRRRLLRR⟩

def treeSlab2RLLRRRRRLL : Tree := .branch .h treeSlab2RLLRRRRRLLL treeSlab2RLLRRRRRLLR
theorem validSlab2RLLRRRRRLL : check treeSlab2RLLRRRRRLL ⟨750000000,875000000,625000000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRRLLL,validSlab2RLLRRRRRLLR⟩

def treeSlab2RLLRRRRRLR : Tree := .branch .h treeSlab2RLLRRRRRLRL treeSlab2RLLRRRRRLRR
theorem validSlab2RLLRRRRRLR : check treeSlab2RLLRRRRRLR ⟨875000000,1000000000,625000000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRRLRL,validSlab2RLLRRRRRLRR⟩

def treeSlab2RLLRRRRRL : Tree := .branch .b treeSlab2RLLRRRRRLL treeSlab2RLLRRRRRLR
theorem validSlab2RLLRRRRRL : check treeSlab2RLLRRRRRL ⟨750000000,1000000000,625000000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRRLL,validSlab2RLLRRRRRLR⟩

def treeSlab2RLLRRRRR : Tree := .branch .j treeSlab2RLLRRRRRL treeSlab2RLLRRRRRR
theorem validSlab2RLLRRRRR : check treeSlab2RLLRRRRR ⟨750000000,1000000000,625000000,750000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRRL,validSlab2RLLRRRRRR⟩

def treeSlab2RLLRRRR : Tree := .branch .a treeSlab2RLLRRRRL treeSlab2RLLRRRRR
theorem validSlab2RLLRRRR : check treeSlab2RLLRRRR ⟨750000000,1000000000,625000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRL,validSlab2RLLRRRRR⟩

def treeSlab2RLLRRR : Tree := .branch .h treeSlab2RLLRRRL treeSlab2RLLRRRR
theorem validSlab2RLLRRR : check treeSlab2RLLRRR ⟨750000000,1000000000,500000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRL,validSlab2RLLRRRR⟩

def treeSlab2RLLRR : Tree := .branch .b treeSlab2RLLRRL treeSlab2RLLRRR
theorem validSlab2RLLRR : check treeSlab2RLLRR ⟨500000000,1000000000,500000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRL,validSlab2RLLRRR⟩

def treeSlab2RLLR : Tree := .branch .j treeSlab2RLLRL treeSlab2RLLRR
theorem validSlab2RLLR : check treeSlab2RLLR ⟨500000000,1000000000,500000000,750000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRL,validSlab2RLLRR⟩

def treeSlab2RLL : Tree := .branch .a treeSlab2RLLL treeSlab2RLLR
theorem validSlab2RLL : check treeSlab2RLL ⟨500000000,1000000000,500000000,750000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLL,validSlab2RLLR⟩

def treeSlab2RLRLLLRRLLRLL : Tree := .branch .h treeSlab2RLRLLLRRLLRLLL treeSlab2RLRLLLRRLLRLLR
theorem validSlab2RLRLLLRRLLRLL : check treeSlab2RLRLLLRRLLRLL ⟨500000000,562500000,750000000,812500000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRLLL,validSlab2RLRLLLRRLLRLLR⟩

def treeSlab2RLRLLLRRLLRLR : Tree := .branch .h treeSlab2RLRLLLRRLLRLRL treeSlab2RLRLLLRRLLRLRR
theorem validSlab2RLRLLLRRLLRLR : check treeSlab2RLRLLLRRLLRLR ⟨562500000,625000000,750000000,812500000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRLRL,validSlab2RLRLLLRRLLRLRR⟩

def treeSlab2RLRLLLRRLLRL : Tree := .branch .b treeSlab2RLRLLLRRLLRLL treeSlab2RLRLLLRRLLRLR
theorem validSlab2RLRLLLRRLLRL : check treeSlab2RLRLLLRRLLRL ⟨500000000,625000000,750000000,812500000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRLL,validSlab2RLRLLLRRLLRLR⟩

def treeSlab2RLRLLLRRLLRRR : Tree := .branch .h treeSlab2RLRLLLRRLLRRRL treeSlab2RLRLLLRRLLRRRR
theorem validSlab2RLRLLLRRLLRRR : check treeSlab2RLRLLLRRLLRRR ⟨562500000,625000000,750000000,812500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRRRL,validSlab2RLRLLLRRLLRRRR⟩

def treeSlab2RLRLLLRRLLRR : Tree := .branch .b treeSlab2RLRLLLRRLLRRL treeSlab2RLRLLLRRLLRRR
theorem validSlab2RLRLLLRRLLRR : check treeSlab2RLRLLLRRLLRR ⟨500000000,625000000,750000000,812500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRRL,validSlab2RLRLLLRRLLRRR⟩

def treeSlab2RLRLLLRRLLR : Tree := .branch .j treeSlab2RLRLLLRRLLRL treeSlab2RLRLLLRRLLRR
theorem validSlab2RLRLLLRRLLR : check treeSlab2RLRLLLRRLLR ⟨500000000,625000000,750000000,812500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRL,validSlab2RLRLLLRRLLRR⟩

def treeSlab2RLRLLLRRLL : Tree := .branch .a treeSlab2RLRLLLRRLLL treeSlab2RLRLLLRRLLR
theorem validSlab2RLRLLLRRLL : check treeSlab2RLRLLLRRLL ⟨500000000,625000000,750000000,812500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLL,validSlab2RLRLLLRRLLR⟩

def treeSlab2RLRLLLRRLRRLL : Tree := .branch .h treeSlab2RLRLLLRRLRRLLL treeSlab2RLRLLLRRLRRLLR
theorem validSlab2RLRLLLRRLRRLL : check treeSlab2RLRLLLRRLRRLL ⟨500000000,562500000,812500000,875000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRLLL,validSlab2RLRLLLRRLRRLLR⟩

def treeSlab2RLRLLLRRLRRLR : Tree := .branch .h treeSlab2RLRLLLRRLRRLRL treeSlab2RLRLLLRRLRRLRR
theorem validSlab2RLRLLLRRLRRLR : check treeSlab2RLRLLLRRLRRLR ⟨562500000,625000000,812500000,875000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRLRL,validSlab2RLRLLLRRLRRLRR⟩

def treeSlab2RLRLLLRRLRRL : Tree := .branch .b treeSlab2RLRLLLRRLRRLL treeSlab2RLRLLLRRLRRLR
theorem validSlab2RLRLLLRRLRRL : check treeSlab2RLRLLLRRLRRL ⟨500000000,625000000,812500000,875000000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRLL,validSlab2RLRLLLRRLRRLR⟩

def treeSlab2RLRLLLRRLRRRRL : Tree := .branch .a treeSlab2RLRLLLRRLRRRRLL treeSlab2RLRLLLRRLRRRRLR
theorem validSlab2RLRLLLRRLRRRRL : check treeSlab2RLRLLLRRLRRRRL ⟨562500000,625000000,812500000,843750000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRRRLL,validSlab2RLRLLLRRLRRRRLR⟩

def treeSlab2RLRLLLRRLRRRRR : Tree := .branch .a treeSlab2RLRLLLRRLRRRRRL treeSlab2RLRLLLRRLRRRRRR
theorem validSlab2RLRLLLRRLRRRRR : check treeSlab2RLRLLLRRLRRRRR ⟨562500000,625000000,843750000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRRRRL,validSlab2RLRLLLRRLRRRRRR⟩

def treeSlab2RLRLLLRRLRRRR : Tree := .branch .h treeSlab2RLRLLLRRLRRRRL treeSlab2RLRLLLRRLRRRRR
theorem validSlab2RLRLLLRRLRRRR : check treeSlab2RLRLLLRRLRRRR ⟨562500000,625000000,812500000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRRRL,validSlab2RLRLLLRRLRRRRR⟩

def treeSlab2RLRLLLRRLRRR : Tree := .branch .b treeSlab2RLRLLLRRLRRRL treeSlab2RLRLLLRRLRRRR
theorem validSlab2RLRLLLRRLRRR : check treeSlab2RLRLLLRRLRRR ⟨500000000,625000000,812500000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRRL,validSlab2RLRLLLRRLRRRR⟩

def treeSlab2RLRLLLRRLRR : Tree := .branch .j treeSlab2RLRLLLRRLRRL treeSlab2RLRLLLRRLRRR
theorem validSlab2RLRLLLRRLRR : check treeSlab2RLRLLLRRLRR ⟨500000000,625000000,812500000,875000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRL,validSlab2RLRLLLRRLRRR⟩

def treeSlab2RLRLLLRRLR : Tree := .branch .a treeSlab2RLRLLLRRLRL treeSlab2RLRLLLRRLRR
theorem validSlab2RLRLLLRRLR : check treeSlab2RLRLLLRRLR ⟨500000000,625000000,812500000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRL,validSlab2RLRLLLRRLRR⟩

def treeSlab2RLRLLLRRL : Tree := .branch .h treeSlab2RLRLLLRRLL treeSlab2RLRLLLRRLR
theorem validSlab2RLRLLLRRL : check treeSlab2RLRLLLRRL ⟨500000000,625000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLL,validSlab2RLRLLLRRLR⟩

def treeSlab2RLRLLLRRRLRRLR : Tree := .branch .a treeSlab2RLRLLLRRRLRRLRL treeSlab2RLRLLLRRRLRRLRR
theorem validSlab2RLRLLLRRRLRRLR : check treeSlab2RLRLLLRRRLRRLR ⟨625000000,687500000,781250000,812500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRLRRLRL,validSlab2RLRLLLRRRLRRLRR⟩

def treeSlab2RLRLLLRRRLRRL : Tree := .branch .h treeSlab2RLRLLLRRRLRRLL treeSlab2RLRLLLRRRLRRLR
theorem validSlab2RLRLLLRRRLRRL : check treeSlab2RLRLLLRRRLRRL ⟨625000000,687500000,750000000,812500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRLRRLL,validSlab2RLRLLLRRRLRRLR⟩

def treeSlab2RLRLLLRRRLRR : Tree := .branch .b treeSlab2RLRLLLRRRLRRL treeSlab2RLRLLLRRRLRRR
theorem validSlab2RLRLLLRRRLRR : check treeSlab2RLRLLLRRRLRR ⟨625000000,750000000,750000000,812500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRLRRL,validSlab2RLRLLLRRRLRRR⟩

def treeSlab2RLRLLLRRRLR : Tree := .branch .j treeSlab2RLRLLLRRRLRL treeSlab2RLRLLLRRRLRR
theorem validSlab2RLRLLLRRRLR : check treeSlab2RLRLLLRRRLR ⟨625000000,750000000,750000000,812500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRLRL,validSlab2RLRLLLRRRLRR⟩

def treeSlab2RLRLLLRRRL : Tree := .branch .a treeSlab2RLRLLLRRRLL treeSlab2RLRLLLRRRLR
theorem validSlab2RLRLLLRRRL : check treeSlab2RLRLLLRRRL ⟨625000000,750000000,750000000,812500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRLL,validSlab2RLRLLLRRRLR⟩

def treeSlab2RLRLLLRRRRRRLL : Tree := .branch .a treeSlab2RLRLLLRRRRRRLLL treeSlab2RLRLLLRRRRRRLLR
theorem validSlab2RLRLLLRRRRRRLL : check treeSlab2RLRLLLRRRRRRLL ⟨625000000,687500000,812500000,843750000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRRLLL,validSlab2RLRLLLRRRRRRLLR⟩

def treeSlab2RLRLLLRRRRRRLRR : Tree := .branch .j treeSlab2RLRLLLRRRRRRLRRL treeSlab2RLRLLLRRRRRRLRRR
theorem validSlab2RLRLLLRRRRRRLRR : check treeSlab2RLRLLLRRRRRRLRR ⟨625000000,687500000,843750000,875000000,218750000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRRLRRL,validSlab2RLRLLLRRRRRRLRRR⟩

def treeSlab2RLRLLLRRRRRRLR : Tree := .branch .a treeSlab2RLRLLLRRRRRRLRL treeSlab2RLRLLLRRRRRRLRR
theorem validSlab2RLRLLLRRRRRRLR : check treeSlab2RLRLLLRRRRRRLR ⟨625000000,687500000,843750000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRRLRL,validSlab2RLRLLLRRRRRRLRR⟩

def treeSlab2RLRLLLRRRRRRL : Tree := .branch .h treeSlab2RLRLLLRRRRRRLL treeSlab2RLRLLLRRRRRRLR
theorem validSlab2RLRLLLRRRRRRL : check treeSlab2RLRLLLRRRRRRL ⟨625000000,687500000,812500000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRRLL,validSlab2RLRLLLRRRRRRLR⟩

def treeSlab2RLRLLLRRRRRRR : Tree := .branch .h treeSlab2RLRLLLRRRRRRRL treeSlab2RLRLLLRRRRRRRR
theorem validSlab2RLRLLLRRRRRRR : check treeSlab2RLRLLLRRRRRRR ⟨687500000,750000000,812500000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRRRL,validSlab2RLRLLLRRRRRRRR⟩

def treeSlab2RLRLLLRRRRRR : Tree := .branch .b treeSlab2RLRLLLRRRRRRL treeSlab2RLRLLLRRRRRRR
theorem validSlab2RLRLLLRRRRRR : check treeSlab2RLRLLLRRRRRR ⟨625000000,750000000,812500000,875000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRRL,validSlab2RLRLLLRRRRRRR⟩

def treeSlab2RLRLLLRRRRR : Tree := .branch .j treeSlab2RLRLLLRRRRRL treeSlab2RLRLLLRRRRRR
theorem validSlab2RLRLLLRRRRR : check treeSlab2RLRLLLRRRRR ⟨625000000,750000000,812500000,875000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRRL,validSlab2RLRLLLRRRRRR⟩

def treeSlab2RLRLLLRRRR : Tree := .branch .a treeSlab2RLRLLLRRRRL treeSlab2RLRLLLRRRRR
theorem validSlab2RLRLLLRRRR : check treeSlab2RLRLLLRRRR ⟨625000000,750000000,812500000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRRL,validSlab2RLRLLLRRRRR⟩

def treeSlab2RLRLLLRRR : Tree := .branch .h treeSlab2RLRLLLRRRL treeSlab2RLRLLLRRRR
theorem validSlab2RLRLLLRRR : check treeSlab2RLRLLLRRR ⟨625000000,750000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRL,validSlab2RLRLLLRRRR⟩

def treeSlab2RLRLLLRR : Tree := .branch .b treeSlab2RLRLLLRRL treeSlab2RLRLLLRRR
theorem validSlab2RLRLLLRR : check treeSlab2RLRLLLRR ⟨500000000,750000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRL,validSlab2RLRLLLRRR⟩

def treeSlab2RLRLLLR : Tree := .branch .j treeSlab2RLRLLLRL treeSlab2RLRLLLRR
theorem validSlab2RLRLLLR : check treeSlab2RLRLLLR ⟨500000000,750000000,750000000,875000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRL,validSlab2RLRLLLRR⟩

def treeSlab2RLRLLL : Tree := .branch .a treeSlab2RLRLLLL treeSlab2RLRLLLR
theorem validSlab2RLRLLL : check treeSlab2RLRLLL ⟨500000000,750000000,750000000,875000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLL,validSlab2RLRLLLR⟩

def treeSlab2RLRLLRRRLLRL : Tree := .branch .b treeSlab2RLRLLRRRLLRLL treeSlab2RLRLLRRRLLRLR
theorem validSlab2RLRLLRRRLLRL : check treeSlab2RLRLLRRRLLRL ⟨500000000,625000000,875000000,937500000,187500000,250000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLLRLL,validSlab2RLRLLRRRLLRLR⟩

def treeSlab2RLRLLRRRLLRRRL : Tree := .branch .a treeSlab2RLRLLRRRLLRRRLL treeSlab2RLRLLRRRLLRRRLR
theorem validSlab2RLRLLRRRLLRRRL : check treeSlab2RLRLLRRRLLRRRL ⟨562500000,625000000,875000000,906250000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLLRRRLL,validSlab2RLRLLRRRLLRRRLR⟩

def treeSlab2RLRLLRRRLLRRR : Tree := .branch .h treeSlab2RLRLLRRRLLRRRL treeSlab2RLRLLRRRLLRRRR
theorem validSlab2RLRLLRRRLLRRR : check treeSlab2RLRLLRRRLLRRR ⟨562500000,625000000,875000000,937500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLLRRRL,validSlab2RLRLLRRRLLRRRR⟩

def treeSlab2RLRLLRRRLLRR : Tree := .branch .b treeSlab2RLRLLRRRLLRRL treeSlab2RLRLLRRRLLRRR
theorem validSlab2RLRLLRRRLLRR : check treeSlab2RLRLLRRRLLRR ⟨500000000,625000000,875000000,937500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLLRRL,validSlab2RLRLLRRRLLRRR⟩

def treeSlab2RLRLLRRRLLR : Tree := .branch .j treeSlab2RLRLLRRRLLRL treeSlab2RLRLLRRRLLRR
theorem validSlab2RLRLLRRRLLR : check treeSlab2RLRLLRRRLLR ⟨500000000,625000000,875000000,937500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLLRL,validSlab2RLRLLRRRLLRR⟩

def treeSlab2RLRLLRRRLL : Tree := .branch .a treeSlab2RLRLLRRRLLL treeSlab2RLRLLRRRLLR
theorem validSlab2RLRLLRRRLL : check treeSlab2RLRLLRRRLL ⟨500000000,625000000,875000000,937500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLLL,validSlab2RLRLLRRRLLR⟩

def treeSlab2RLRLLRRRL : Tree := .branch .h treeSlab2RLRLLRRRLL treeSlab2RLRLLRRRLR
theorem validSlab2RLRLLRRRL : check treeSlab2RLRLLRRRL ⟨500000000,625000000,875000000,1000000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRLL,validSlab2RLRLLRRRLR⟩

def treeSlab2RLRLLRRRRLRRLLR : Tree := .branch .j treeSlab2RLRLLRRRRLRRLLRL treeSlab2RLRLLRRRRLRRLLRR
theorem validSlab2RLRLLRRRRLRRLLR : check treeSlab2RLRLLRRRRLRRLLR ⟨625000000,687500000,875000000,906250000,218750000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRRLLRL,validSlab2RLRLLRRRRLRRLLRR⟩

def treeSlab2RLRLLRRRRLRRLL : Tree := .branch .a treeSlab2RLRLLRRRRLRRLLL treeSlab2RLRLLRRRRLRRLLR
theorem validSlab2RLRLLRRRRLRRLL : check treeSlab2RLRLLRRRRLRRLL ⟨625000000,687500000,875000000,906250000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRRLLL,validSlab2RLRLLRRRRLRRLLR⟩

def treeSlab2RLRLLRRRRLRRLR : Tree := .branch .a treeSlab2RLRLLRRRRLRRLRL treeSlab2RLRLLRRRRLRRLRR
theorem validSlab2RLRLLRRRRLRRLR : check treeSlab2RLRLLRRRRLRRLR ⟨625000000,687500000,906250000,937500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRRLRL,validSlab2RLRLLRRRRLRRLRR⟩

def treeSlab2RLRLLRRRRLRRL : Tree := .branch .h treeSlab2RLRLLRRRRLRRLL treeSlab2RLRLLRRRRLRRLR
theorem validSlab2RLRLLRRRRLRRL : check treeSlab2RLRLLRRRRLRRL ⟨625000000,687500000,875000000,937500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRRLL,validSlab2RLRLLRRRRLRRLR⟩

def treeSlab2RLRLLRRRRLRRR : Tree := .branch .h treeSlab2RLRLLRRRRLRRRL treeSlab2RLRLLRRRRLRRRR
theorem validSlab2RLRLLRRRRLRRR : check treeSlab2RLRLLRRRRLRRR ⟨687500000,750000000,875000000,937500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRRRL,validSlab2RLRLLRRRRLRRRR⟩

def treeSlab2RLRLLRRRRLRR : Tree := .branch .b treeSlab2RLRLLRRRRLRRL treeSlab2RLRLLRRRRLRRR
theorem validSlab2RLRLLRRRRLRR : check treeSlab2RLRLLRRRRLRR ⟨625000000,750000000,875000000,937500000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRRL,validSlab2RLRLLRRRRLRRR⟩

def treeSlab2RLRLLRRRRLR : Tree := .branch .j treeSlab2RLRLLRRRRLRL treeSlab2RLRLLRRRRLRR
theorem validSlab2RLRLLRRRRLR : check treeSlab2RLRLLRRRRLR ⟨625000000,750000000,875000000,937500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLRL,validSlab2RLRLLRRRRLRR⟩

def treeSlab2RLRLLRRRRL : Tree := .branch .a treeSlab2RLRLLRRRRLL treeSlab2RLRLLRRRRLR
theorem validSlab2RLRLLRRRRL : check treeSlab2RLRLLRRRRL ⟨625000000,750000000,875000000,937500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRLL,validSlab2RLRLLRRRRLR⟩

def treeSlab2RLRLLRRRRRRR : Tree := .branch .b treeSlab2RLRLLRRRRRRRL treeSlab2RLRLLRRRRRRRR
theorem validSlab2RLRLLRRRRRRR : check treeSlab2RLRLLRRRRRRR ⟨625000000,750000000,937500000,1000000000,187500000,250000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRRRRL,validSlab2RLRLLRRRRRRRR⟩

def treeSlab2RLRLLRRRRRR : Tree := .branch .j treeSlab2RLRLLRRRRRRL treeSlab2RLRLLRRRRRRR
theorem validSlab2RLRLLRRRRRR : check treeSlab2RLRLLRRRRRR ⟨625000000,750000000,937500000,1000000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRRRL,validSlab2RLRLLRRRRRRR⟩

def treeSlab2RLRLLRRRRR : Tree := .branch .a treeSlab2RLRLLRRRRRL treeSlab2RLRLLRRRRRR
theorem validSlab2RLRLLRRRRR : check treeSlab2RLRLLRRRRR ⟨625000000,750000000,937500000,1000000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRRL,validSlab2RLRLLRRRRRR⟩

def treeSlab2RLRLLRRRR : Tree := .branch .h treeSlab2RLRLLRRRRL treeSlab2RLRLLRRRRR
theorem validSlab2RLRLLRRRR : check treeSlab2RLRLLRRRR ⟨625000000,750000000,875000000,1000000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRRL,validSlab2RLRLLRRRRR⟩

def treeSlab2RLRLLRRR : Tree := .branch .b treeSlab2RLRLLRRRL treeSlab2RLRLLRRRR
theorem validSlab2RLRLLRRR : check treeSlab2RLRLLRRR ⟨500000000,750000000,875000000,1000000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRRL,validSlab2RLRLLRRRR⟩

def treeSlab2RLRLLRR : Tree := .branch .j treeSlab2RLRLLRRL treeSlab2RLRLLRRR
theorem validSlab2RLRLLRR : check treeSlab2RLRLLRR ⟨500000000,750000000,875000000,1000000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRRL,validSlab2RLRLLRRR⟩

def treeSlab2RLRLLR : Tree := .branch .a treeSlab2RLRLLRL treeSlab2RLRLLRR
theorem validSlab2RLRLLR : check treeSlab2RLRLLR ⟨500000000,750000000,875000000,1000000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLRL,validSlab2RLRLLRR⟩

def treeSlab2RLRLL : Tree := .branch .h treeSlab2RLRLLL treeSlab2RLRLLR
theorem validSlab2RLRLL : check treeSlab2RLRLL ⟨500000000,750000000,750000000,1000000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLL,validSlab2RLRLLR⟩

def treeSlab2RLRLRLRRL : Tree := .branch .h treeSlab2RLRLRLRRLL treeSlab2RLRLRLRRLR
theorem validSlab2RLRLRLRRL : check treeSlab2RLRLRLRRL ⟨750000000,875000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRLRRLL,validSlab2RLRLRLRRLR⟩

def treeSlab2RLRLRLRR : Tree := .branch .b treeSlab2RLRLRLRRL treeSlab2RLRLRLRRR
theorem validSlab2RLRLRLRR : check treeSlab2RLRLRLRR ⟨750000000,1000000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRLRRL,validSlab2RLRLRLRRR⟩

def treeSlab2RLRLRLR : Tree := .branch .j treeSlab2RLRLRLRL treeSlab2RLRLRLRR
theorem validSlab2RLRLRLR : check treeSlab2RLRLRLR ⟨750000000,1000000000,750000000,875000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRLRL,validSlab2RLRLRLRR⟩

def treeSlab2RLRLRL : Tree := .branch .a treeSlab2RLRLRLL treeSlab2RLRLRLR
theorem validSlab2RLRLRL : check treeSlab2RLRLRL ⟨750000000,1000000000,750000000,875000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRLL,validSlab2RLRLRLR⟩

def treeSlab2RLRLRRRRL : Tree := .branch .h treeSlab2RLRLRRRRLL treeSlab2RLRLRRRRLR
theorem validSlab2RLRLRRRRL : check treeSlab2RLRLRRRRL ⟨750000000,875000000,875000000,1000000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRRRRLL,validSlab2RLRLRRRRLR⟩

def treeSlab2RLRLRRRR : Tree := .branch .b treeSlab2RLRLRRRRL treeSlab2RLRLRRRRR
theorem validSlab2RLRLRRRR : check treeSlab2RLRLRRRR ⟨750000000,1000000000,875000000,1000000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRRRRL,validSlab2RLRLRRRRR⟩

def treeSlab2RLRLRRR : Tree := .branch .j treeSlab2RLRLRRRL treeSlab2RLRLRRRR
theorem validSlab2RLRLRRR : check treeSlab2RLRLRRR ⟨750000000,1000000000,875000000,1000000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRRRL,validSlab2RLRLRRRR⟩

def treeSlab2RLRLRR : Tree := .branch .a treeSlab2RLRLRRL treeSlab2RLRLRRR
theorem validSlab2RLRLRR : check treeSlab2RLRLRR ⟨750000000,1000000000,875000000,1000000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRRL,validSlab2RLRLRRR⟩

def treeSlab2RLRLR : Tree := .branch .h treeSlab2RLRLRL treeSlab2RLRLRR
theorem validSlab2RLRLR : check treeSlab2RLRLR ⟨750000000,1000000000,750000000,1000000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLRL,validSlab2RLRLRR⟩

def treeSlab2RLRL : Tree := .branch .b treeSlab2RLRLL treeSlab2RLRLR
theorem validSlab2RLRL : check treeSlab2RLRL ⟨500000000,1000000000,750000000,1000000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLL,validSlab2RLRLR⟩

def treeSlab2RLRRLLLLL : Tree := .branch .b treeSlab2RLRRLLLLLL treeSlab2RLRRLLLLLR
theorem validSlab2RLRRLLLLL : check treeSlab2RLRRLLLLL ⟨500000000,750000000,750000000,875000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLLL,validSlab2RLRRLLLLLR⟩

def treeSlab2RLRRLLLLRLLLLLL : Tree := .branch .a treeSlab2RLRRLLLLRLLLLLLL treeSlab2RLRRLLLLRLLLLLLR
theorem validSlab2RLRRLLLLRLLLLLL : check treeSlab2RLRRLLLLRLLLLLL ⟨500000000,562500000,750000000,781250000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLLLLL,validSlab2RLRRLLLLRLLLLLLR⟩

def treeSlab2RLRRLLLLRLLLLLR : Tree := .branch .a treeSlab2RLRRLLLLRLLLLLRL treeSlab2RLRRLLLLRLLLLLRR
theorem validSlab2RLRRLLLLRLLLLLR : check treeSlab2RLRRLLLLRLLLLLR ⟨500000000,562500000,781250000,812500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLLLRL,validSlab2RLRRLLLLRLLLLLRR⟩

def treeSlab2RLRRLLLLRLLLLL : Tree := .branch .h treeSlab2RLRRLLLLRLLLLLL treeSlab2RLRRLLLLRLLLLLR
theorem validSlab2RLRRLLLLRLLLLL : check treeSlab2RLRRLLLLRLLLLL ⟨500000000,562500000,750000000,812500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLLLL,validSlab2RLRRLLLLRLLLLLR⟩

def treeSlab2RLRRLLLLRLLLLR : Tree := .branch .h treeSlab2RLRRLLLLRLLLLRL treeSlab2RLRRLLLLRLLLLRR
theorem validSlab2RLRRLLLLRLLLLR : check treeSlab2RLRRLLLLRLLLLR ⟨562500000,625000000,750000000,812500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLLRL,validSlab2RLRRLLLLRLLLLRR⟩

def treeSlab2RLRRLLLLRLLLL : Tree := .branch .b treeSlab2RLRRLLLLRLLLLL treeSlab2RLRRLLLLRLLLLR
theorem validSlab2RLRRLLLLRLLLL : check treeSlab2RLRRLLLLRLLLL ⟨500000000,625000000,750000000,812500000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLLL,validSlab2RLRRLLLLRLLLLR⟩

def treeSlab2RLRRLLLLRLLLRL : Tree := .branch .h treeSlab2RLRRLLLLRLLLRLL treeSlab2RLRRLLLLRLLLRLR
theorem validSlab2RLRRLLLLRLLLRL : check treeSlab2RLRRLLLLRLLLRL ⟨500000000,562500000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRLL,validSlab2RLRRLLLLRLLLRLR⟩

def treeSlab2RLRRLLLLRLLLRRLR : Tree := .branch .j treeSlab2RLRRLLLLRLLLRRLRL treeSlab2RLRRLLLLRLLLRRLRR
theorem validSlab2RLRRLLLLRLLLRRLR : check treeSlab2RLRRLLLLRLLLRRLR ⟨562500000,625000000,750000000,781250000,281250000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRRLRL,validSlab2RLRRLLLLRLLLRRLRR⟩

def treeSlab2RLRRLLLLRLLLRRL : Tree := .branch .a treeSlab2RLRRLLLLRLLLRRLL treeSlab2RLRRLLLLRLLLRRLR
theorem validSlab2RLRRLLLLRLLLRRL : check treeSlab2RLRRLLLLRLLLRRL ⟨562500000,625000000,750000000,781250000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRRLL,validSlab2RLRRLLLLRLLLRRLR⟩

def treeSlab2RLRRLLLLRLLLRRRL : Tree := .branch .j treeSlab2RLRRLLLLRLLLRRRLL treeSlab2RLRRLLLLRLLLRRRLR
theorem validSlab2RLRRLLLLRLLLRRRL : check treeSlab2RLRRLLLLRLLLRRRL ⟨562500000,625000000,781250000,812500000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRRRLL,validSlab2RLRRLLLLRLLLRRRLR⟩

def treeSlab2RLRRLLLLRLLLRRRR : Tree := .branch .j treeSlab2RLRRLLLLRLLLRRRRL treeSlab2RLRRLLLLRLLLRRRRR
theorem validSlab2RLRRLLLLRLLLRRRR : check treeSlab2RLRRLLLLRLLLRRRR ⟨562500000,625000000,781250000,812500000,281250000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRRRRL,validSlab2RLRRLLLLRLLLRRRRR⟩

def treeSlab2RLRRLLLLRLLLRRR : Tree := .branch .a treeSlab2RLRRLLLLRLLLRRRL treeSlab2RLRRLLLLRLLLRRRR
theorem validSlab2RLRRLLLLRLLLRRR : check treeSlab2RLRRLLLLRLLLRRR ⟨562500000,625000000,781250000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRRRL,validSlab2RLRRLLLLRLLLRRRR⟩

def treeSlab2RLRRLLLLRLLLRR : Tree := .branch .h treeSlab2RLRRLLLLRLLLRRL treeSlab2RLRRLLLLRLLLRRR
theorem validSlab2RLRRLLLLRLLLRR : check treeSlab2RLRRLLLLRLLLRR ⟨562500000,625000000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRRL,validSlab2RLRRLLLLRLLLRRR⟩

def treeSlab2RLRRLLLLRLLLR : Tree := .branch .b treeSlab2RLRRLLLLRLLLRL treeSlab2RLRRLLLLRLLLRR
theorem validSlab2RLRRLLLLRLLLR : check treeSlab2RLRRLLLLRLLLR ⟨500000000,625000000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRL,validSlab2RLRRLLLLRLLLRR⟩

def treeSlab2RLRRLLLLRLLL : Tree := .branch .j treeSlab2RLRRLLLLRLLLL treeSlab2RLRRLLLLRLLLR
theorem validSlab2RLRRLLLLRLLL : check treeSlab2RLRRLLLLRLLL ⟨500000000,625000000,750000000,812500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLL,validSlab2RLRRLLLLRLLLR⟩

def treeSlab2RLRRLLLLRLLRL : Tree := .branch .b treeSlab2RLRRLLLLRLLRLL treeSlab2RLRRLLLLRLLRLR
theorem validSlab2RLRRLLLLRLLRL : check treeSlab2RLRRLLLLRLLRL ⟨500000000,625000000,750000000,812500000,312500000,375000000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRLL,validSlab2RLRRLLLLRLLRLR⟩

def treeSlab2RLRRLLLLRLLRRL : Tree := .branch .h treeSlab2RLRRLLLLRLLRRLL treeSlab2RLRRLLLLRLLRRLR
theorem validSlab2RLRRLLLLRLLRRL : check treeSlab2RLRRLLLLRLLRRL ⟨500000000,562500000,750000000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRRLL,validSlab2RLRRLLLLRLLRRLR⟩

def treeSlab2RLRRLLLLRLLRRRLL : Tree := .branch .j treeSlab2RLRRLLLLRLLRRRLLL treeSlab2RLRRLLLLRLLRRRLLR
theorem validSlab2RLRRLLLLRLLRRRLL : check treeSlab2RLRRLLLLRLLRRRLL ⟨562500000,625000000,750000000,781250000,312500000,343750000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRRRLLL,validSlab2RLRRLLLLRLLRRRLLR⟩

def treeSlab2RLRRLLLLRLLRRRL : Tree := .branch .a treeSlab2RLRRLLLLRLLRRRLL treeSlab2RLRRLLLLRLLRRRLR
theorem validSlab2RLRRLLLLRLLRRRL : check treeSlab2RLRRLLLLRLLRRRL ⟨562500000,625000000,750000000,781250000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRRRLL,validSlab2RLRRLLLLRLLRRRLR⟩

def treeSlab2RLRRLLLLRLLRRR : Tree := .branch .h treeSlab2RLRRLLLLRLLRRRL treeSlab2RLRRLLLLRLLRRRR
theorem validSlab2RLRRLLLLRLLRRR : check treeSlab2RLRRLLLLRLLRRR ⟨562500000,625000000,750000000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRRRL,validSlab2RLRRLLLLRLLRRRR⟩

def treeSlab2RLRRLLLLRLLRR : Tree := .branch .b treeSlab2RLRRLLLLRLLRRL treeSlab2RLRRLLLLRLLRRR
theorem validSlab2RLRRLLLLRLLRR : check treeSlab2RLRRLLLLRLLRR ⟨500000000,625000000,750000000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRRL,validSlab2RLRRLLLLRLLRRR⟩

def treeSlab2RLRRLLLLRLLR : Tree := .branch .j treeSlab2RLRRLLLLRLLRL treeSlab2RLRRLLLLRLLRR
theorem validSlab2RLRRLLLLRLLR : check treeSlab2RLRRLLLLRLLR ⟨500000000,625000000,750000000,812500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRL,validSlab2RLRRLLLLRLLRR⟩

def treeSlab2RLRRLLLLRLL : Tree := .branch .a treeSlab2RLRRLLLLRLLL treeSlab2RLRRLLLLRLLR
theorem validSlab2RLRRLLLLRLL : check treeSlab2RLRRLLLLRLL ⟨500000000,625000000,750000000,812500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLL,validSlab2RLRRLLLLRLLR⟩

def treeSlab2RLRRLLLLRLRLL : Tree := .branch .b treeSlab2RLRRLLLLRLRLLL treeSlab2RLRRLLLLRLRLLR
theorem validSlab2RLRRLLLLRLRLL : check treeSlab2RLRRLLLLRLRLL ⟨500000000,625000000,812500000,875000000,250000000,312500000,125000000,187500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLLL,validSlab2RLRRLLLLRLRLLR⟩

def treeSlab2RLRRLLLLRLRLRL : Tree := .branch .h treeSlab2RLRRLLLLRLRLRLL treeSlab2RLRRLLLLRLRLRLR
theorem validSlab2RLRRLLLLRLRLRL : check treeSlab2RLRRLLLLRLRLRL ⟨500000000,562500000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLRLL,validSlab2RLRRLLLLRLRLRLR⟩

def treeSlab2RLRRLLLLRLRLRRLL : Tree := .branch .j treeSlab2RLRRLLLLRLRLRRLLL treeSlab2RLRRLLLLRLRLRRLLR
theorem validSlab2RLRRLLLLRLRLRRLL : check treeSlab2RLRRLLLLRLRLRRLL ⟨562500000,625000000,812500000,843750000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLRRLLL,validSlab2RLRRLLLLRLRLRRLLR⟩

def treeSlab2RLRRLLLLRLRLRRL : Tree := .branch .a treeSlab2RLRRLLLLRLRLRRLL treeSlab2RLRRLLLLRLRLRRLR
theorem validSlab2RLRRLLLLRLRLRRL : check treeSlab2RLRRLLLLRLRLRRL ⟨562500000,625000000,812500000,843750000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLRRLL,validSlab2RLRRLLLLRLRLRRLR⟩

def treeSlab2RLRRLLLLRLRLRRR : Tree := .branch .a treeSlab2RLRRLLLLRLRLRRRL treeSlab2RLRRLLLLRLRLRRRR
theorem validSlab2RLRRLLLLRLRLRRR : check treeSlab2RLRRLLLLRLRLRRR ⟨562500000,625000000,843750000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLRRRL,validSlab2RLRRLLLLRLRLRRRR⟩

def treeSlab2RLRRLLLLRLRLRR : Tree := .branch .h treeSlab2RLRRLLLLRLRLRRL treeSlab2RLRRLLLLRLRLRRR
theorem validSlab2RLRRLLLLRLRLRR : check treeSlab2RLRRLLLLRLRLRR ⟨562500000,625000000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLRRL,validSlab2RLRRLLLLRLRLRRR⟩

def treeSlab2RLRRLLLLRLRLR : Tree := .branch .b treeSlab2RLRRLLLLRLRLRL treeSlab2RLRRLLLLRLRLRR
theorem validSlab2RLRRLLLLRLRLR : check treeSlab2RLRRLLLLRLRLR ⟨500000000,625000000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLRL,validSlab2RLRRLLLLRLRLRR⟩

def treeSlab2RLRRLLLLRLRL : Tree := .branch .j treeSlab2RLRRLLLLRLRLL treeSlab2RLRRLLLLRLRLR
theorem validSlab2RLRRLLLLRLRL : check treeSlab2RLRRLLLLRLRL ⟨500000000,625000000,812500000,875000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLL,validSlab2RLRRLLLLRLRLR⟩

def treeSlab2RLRRLLLLRLRR : Tree := .branch .j treeSlab2RLRRLLLLRLRRL treeSlab2RLRRLLLLRLRRR
theorem validSlab2RLRRLLLLRLRR : check treeSlab2RLRRLLLLRLRR ⟨500000000,625000000,812500000,875000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRRL,validSlab2RLRRLLLLRLRRR⟩

def treeSlab2RLRRLLLLRLR : Tree := .branch .a treeSlab2RLRRLLLLRLRL treeSlab2RLRRLLLLRLRR
theorem validSlab2RLRRLLLLRLR : check treeSlab2RLRRLLLLRLR ⟨500000000,625000000,812500000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRL,validSlab2RLRRLLLLRLRR⟩

def treeSlab2RLRRLLLLRL : Tree := .branch .h treeSlab2RLRRLLLLRLL treeSlab2RLRRLLLLRLR
theorem validSlab2RLRRLLLLRL : check treeSlab2RLRRLLLLRL ⟨500000000,625000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLL,validSlab2RLRRLLLLRLR⟩

def treeSlab2RLRRLLLLRRLLRLLL : Tree := .branch .j treeSlab2RLRRLLLLRRLLRLLLL treeSlab2RLRRLLLLRRLLRLLLR
theorem validSlab2RLRRLLLLRRLLRLLL : check treeSlab2RLRRLLLLRRLLRLLL ⟨625000000,687500000,750000000,781250000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLLLL,validSlab2RLRRLLLLRRLLRLLLR⟩

def treeSlab2RLRRLLLLRRLLRLLR : Tree := .branch .j treeSlab2RLRRLLLLRRLLRLLRL treeSlab2RLRRLLLLRRLLRLLRR
theorem validSlab2RLRRLLLLRRLLRLLR : check treeSlab2RLRRLLLLRRLLRLLR ⟨625000000,687500000,750000000,781250000,281250000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLLRL,validSlab2RLRRLLLLRRLLRLLRR⟩

def treeSlab2RLRRLLLLRRLLRLL : Tree := .branch .a treeSlab2RLRRLLLLRRLLRLLL treeSlab2RLRRLLLLRRLLRLLR
theorem validSlab2RLRRLLLLRRLLRLL : check treeSlab2RLRRLLLLRRLLRLL ⟨625000000,687500000,750000000,781250000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLLL,validSlab2RLRRLLLLRRLLRLLR⟩

def treeSlab2RLRRLLLLRRLLRLRL : Tree := .branch .j treeSlab2RLRRLLLLRRLLRLRLL treeSlab2RLRRLLLLRRLLRLRLR
theorem validSlab2RLRRLLLLRRLLRLRL : check treeSlab2RLRRLLLLRRLLRLRL ⟨625000000,687500000,781250000,812500000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLRLL,validSlab2RLRRLLLLRRLLRLRLR⟩

def treeSlab2RLRRLLLLRRLLRLRR : Tree := .branch .j treeSlab2RLRRLLLLRRLLRLRRL treeSlab2RLRRLLLLRRLLRLRRR
theorem validSlab2RLRRLLLLRRLLRLRR : check treeSlab2RLRRLLLLRRLLRLRR ⟨625000000,687500000,781250000,812500000,281250000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLRRL,validSlab2RLRRLLLLRRLLRLRRR⟩

def treeSlab2RLRRLLLLRRLLRLR : Tree := .branch .a treeSlab2RLRRLLLLRRLLRLRL treeSlab2RLRRLLLLRRLLRLRR
theorem validSlab2RLRRLLLLRRLLRLR : check treeSlab2RLRRLLLLRRLLRLR ⟨625000000,687500000,781250000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLRL,validSlab2RLRRLLLLRRLLRLRR⟩

def treeSlab2RLRRLLLLRRLLRL : Tree := .branch .h treeSlab2RLRRLLLLRRLLRLL treeSlab2RLRRLLLLRRLLRLR
theorem validSlab2RLRRLLLLRRLLRL : check treeSlab2RLRRLLLLRRLLRL ⟨625000000,687500000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRLL,validSlab2RLRRLLLLRRLLRLR⟩

def treeSlab2RLRRLLLLRRLLRRL : Tree := .branch .a treeSlab2RLRRLLLLRRLLRRLL treeSlab2RLRRLLLLRRLLRRLR
theorem validSlab2RLRRLLLLRRLLRRL : check treeSlab2RLRRLLLLRRLLRRL ⟨687500000,750000000,750000000,781250000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRRLL,validSlab2RLRRLLLLRRLLRRLR⟩

def treeSlab2RLRRLLLLRRLLRRR : Tree := .branch .a treeSlab2RLRRLLLLRRLLRRRL treeSlab2RLRRLLLLRRLLRRRR
theorem validSlab2RLRRLLLLRRLLRRR : check treeSlab2RLRRLLLLRRLLRRR ⟨687500000,750000000,781250000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRRRL,validSlab2RLRRLLLLRRLLRRRR⟩

def treeSlab2RLRRLLLLRRLLRR : Tree := .branch .h treeSlab2RLRRLLLLRRLLRRL treeSlab2RLRRLLLLRRLLRRR
theorem validSlab2RLRRLLLLRRLLRR : check treeSlab2RLRRLLLLRRLLRR ⟨687500000,750000000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRRL,validSlab2RLRRLLLLRRLLRRR⟩

def treeSlab2RLRRLLLLRRLLR : Tree := .branch .b treeSlab2RLRRLLLLRRLLRL treeSlab2RLRRLLLLRRLLRR
theorem validSlab2RLRRLLLLRRLLR : check treeSlab2RLRRLLLLRRLLR ⟨625000000,750000000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRL,validSlab2RLRRLLLLRRLLRR⟩

def treeSlab2RLRRLLLLRRLL : Tree := .branch .j treeSlab2RLRRLLLLRRLLL treeSlab2RLRRLLLLRRLLR
theorem validSlab2RLRRLLLLRRLL : check treeSlab2RLRRLLLLRRLL ⟨625000000,750000000,750000000,812500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLL,validSlab2RLRRLLLLRRLLR⟩

def treeSlab2RLRRLLLLRRLRRLLL : Tree := .branch .j treeSlab2RLRRLLLLRRLRRLLLL treeSlab2RLRRLLLLRRLRRLLLR
theorem validSlab2RLRRLLLLRRLRRLLL : check treeSlab2RLRRLLLLRRLRRLLL ⟨625000000,687500000,750000000,781250000,312500000,343750000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRLLLL,validSlab2RLRRLLLLRRLRRLLLR⟩

def treeSlab2RLRRLLLLRRLRRLL : Tree := .branch .a treeSlab2RLRRLLLLRRLRRLLL treeSlab2RLRRLLLLRRLRRLLR
theorem validSlab2RLRRLLLLRRLRRLL : check treeSlab2RLRRLLLLRRLRRLL ⟨625000000,687500000,750000000,781250000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRLLL,validSlab2RLRRLLLLRRLRRLLR⟩

def treeSlab2RLRRLLLLRRLRRLRL : Tree := .branch .j treeSlab2RLRRLLLLRRLRRLRLL treeSlab2RLRRLLLLRRLRRLRLR
theorem validSlab2RLRRLLLLRRLRRLRL : check treeSlab2RLRRLLLLRRLRRLRL ⟨625000000,687500000,781250000,812500000,312500000,343750000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRLRLL,validSlab2RLRRLLLLRRLRRLRLR⟩

def treeSlab2RLRRLLLLRRLRRLR : Tree := .branch .a treeSlab2RLRRLLLLRRLRRLRL treeSlab2RLRRLLLLRRLRRLRR
theorem validSlab2RLRRLLLLRRLRRLR : check treeSlab2RLRRLLLLRRLRRLR ⟨625000000,687500000,781250000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRLRL,validSlab2RLRRLLLLRRLRRLRR⟩

def treeSlab2RLRRLLLLRRLRRL : Tree := .branch .h treeSlab2RLRRLLLLRRLRRLL treeSlab2RLRRLLLLRRLRRLR
theorem validSlab2RLRRLLLLRRLRRL : check treeSlab2RLRRLLLLRRLRRL ⟨625000000,687500000,750000000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRLL,validSlab2RLRRLLLLRRLRRLR⟩

def treeSlab2RLRRLLLLRRLRRR : Tree := .branch .h treeSlab2RLRRLLLLRRLRRRL treeSlab2RLRRLLLLRRLRRRR
theorem validSlab2RLRRLLLLRRLRRR : check treeSlab2RLRRLLLLRRLRRR ⟨687500000,750000000,750000000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRRL,validSlab2RLRRLLLLRRLRRRR⟩

def treeSlab2RLRRLLLLRRLRR : Tree := .branch .b treeSlab2RLRRLLLLRRLRRL treeSlab2RLRRLLLLRRLRRR
theorem validSlab2RLRRLLLLRRLRR : check treeSlab2RLRRLLLLRRLRR ⟨625000000,750000000,750000000,812500000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRRL,validSlab2RLRRLLLLRRLRRR⟩

def treeSlab2RLRRLLLLRRLR : Tree := .branch .j treeSlab2RLRRLLLLRRLRL treeSlab2RLRRLLLLRRLRR
theorem validSlab2RLRRLLLLRRLR : check treeSlab2RLRRLLLLRRLR ⟨625000000,750000000,750000000,812500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRL,validSlab2RLRRLLLLRRLRR⟩

def treeSlab2RLRRLLLLRRL : Tree := .branch .a treeSlab2RLRRLLLLRRLL treeSlab2RLRRLLLLRRLR
theorem validSlab2RLRRLLLLRRL : check treeSlab2RLRRLLLLRRL ⟨625000000,750000000,750000000,812500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLL,validSlab2RLRRLLLLRRLR⟩

def treeSlab2RLRRLLLLRRRLRLLL : Tree := .branch .j treeSlab2RLRRLLLLRRRLRLLLL treeSlab2RLRRLLLLRRRLRLLLR
theorem validSlab2RLRRLLLLRRRLRLLL : check treeSlab2RLRRLLLLRRRLRLLL ⟨625000000,687500000,812500000,843750000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLLLL,validSlab2RLRRLLLLRRRLRLLLR⟩

def treeSlab2RLRRLLLLRRRLRLLR : Tree := .branch .j treeSlab2RLRRLLLLRRRLRLLRL treeSlab2RLRRLLLLRRRLRLLRR
theorem validSlab2RLRRLLLLRRRLRLLR : check treeSlab2RLRRLLLLRRRLRLLR ⟨625000000,687500000,812500000,843750000,281250000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLLRL,validSlab2RLRRLLLLRRRLRLLRR⟩

def treeSlab2RLRRLLLLRRRLRLL : Tree := .branch .a treeSlab2RLRRLLLLRRRLRLLL treeSlab2RLRRLLLLRRRLRLLR
theorem validSlab2RLRRLLLLRRRLRLL : check treeSlab2RLRRLLLLRRRLRLL ⟨625000000,687500000,812500000,843750000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLLL,validSlab2RLRRLLLLRRRLRLLR⟩

def treeSlab2RLRRLLLLRRRLRLRLR : Tree := .branch .b treeSlab2RLRRLLLLRRRLRLRLRL treeSlab2RLRRLLLLRRRLRLRLRR
theorem validSlab2RLRRLLLLRRRLRLRLR : check treeSlab2RLRRLLLLRRRLRLRLR ⟨625000000,687500000,843750000,875000000,250000000,281250000,218750000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLRLRL,validSlab2RLRRLLLLRRRLRLRLRR⟩

def treeSlab2RLRRLLLLRRRLRLRL : Tree := .branch .j treeSlab2RLRRLLLLRRRLRLRLL treeSlab2RLRRLLLLRRRLRLRLR
theorem validSlab2RLRRLLLLRRRLRLRL : check treeSlab2RLRRLLLLRRRLRLRL ⟨625000000,687500000,843750000,875000000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLRLL,validSlab2RLRRLLLLRRRLRLRLR⟩

def treeSlab2RLRRLLLLRRRLRLR : Tree := .branch .a treeSlab2RLRRLLLLRRRLRLRL treeSlab2RLRRLLLLRRRLRLRR
theorem validSlab2RLRRLLLLRRRLRLR : check treeSlab2RLRRLLLLRRRLRLR ⟨625000000,687500000,843750000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLRL,validSlab2RLRRLLLLRRRLRLRR⟩

def treeSlab2RLRRLLLLRRRLRL : Tree := .branch .h treeSlab2RLRRLLLLRRRLRLL treeSlab2RLRRLLLLRRRLRLR
theorem validSlab2RLRRLLLLRRRLRL : check treeSlab2RLRRLLLLRRRLRL ⟨625000000,687500000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRLL,validSlab2RLRRLLLLRRRLRLR⟩

def treeSlab2RLRRLLLLRRRLRRL : Tree := .branch .a treeSlab2RLRRLLLLRRRLRRLL treeSlab2RLRRLLLLRRRLRRLR
theorem validSlab2RLRRLLLLRRRLRRL : check treeSlab2RLRRLLLLRRRLRRL ⟨687500000,750000000,812500000,843750000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRRLL,validSlab2RLRRLLLLRRRLRRLR⟩

def treeSlab2RLRRLLLLRRRLRRR : Tree := .branch .a treeSlab2RLRRLLLLRRRLRRRL treeSlab2RLRRLLLLRRRLRRRR
theorem validSlab2RLRRLLLLRRRLRRR : check treeSlab2RLRRLLLLRRRLRRR ⟨687500000,750000000,843750000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRRRL,validSlab2RLRRLLLLRRRLRRRR⟩

def treeSlab2RLRRLLLLRRRLRR : Tree := .branch .h treeSlab2RLRRLLLLRRRLRRL treeSlab2RLRRLLLLRRRLRRR
theorem validSlab2RLRRLLLLRRRLRR : check treeSlab2RLRRLLLLRRRLRR ⟨687500000,750000000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRRL,validSlab2RLRRLLLLRRRLRRR⟩

def treeSlab2RLRRLLLLRRRLR : Tree := .branch .b treeSlab2RLRRLLLLRRRLRL treeSlab2RLRRLLLLRRRLRR
theorem validSlab2RLRRLLLLRRRLR : check treeSlab2RLRRLLLLRRRLR ⟨625000000,750000000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRL,validSlab2RLRRLLLLRRRLRR⟩

def treeSlab2RLRRLLLLRRRL : Tree := .branch .j treeSlab2RLRRLLLLRRRLL treeSlab2RLRRLLLLRRRLR
theorem validSlab2RLRRLLLLRRRL : check treeSlab2RLRRLLLLRRRL ⟨625000000,750000000,812500000,875000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLL,validSlab2RLRRLLLLRRRLR⟩

def treeSlab2RLRRLLLLRRRRRL : Tree := .branch .h treeSlab2RLRRLLLLRRRRRLL treeSlab2RLRRLLLLRRRRRLR
theorem validSlab2RLRRLLLLRRRRRL : check treeSlab2RLRRLLLLRRRRRL ⟨625000000,687500000,812500000,875000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRRRLL,validSlab2RLRRLLLLRRRRRLR⟩

def treeSlab2RLRRLLLLRRRRRR : Tree := .branch .h treeSlab2RLRRLLLLRRRRRRL treeSlab2RLRRLLLLRRRRRRR
theorem validSlab2RLRRLLLLRRRRRR : check treeSlab2RLRRLLLLRRRRRR ⟨687500000,750000000,812500000,875000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRRRRL,validSlab2RLRRLLLLRRRRRRR⟩

def treeSlab2RLRRLLLLRRRRR : Tree := .branch .b treeSlab2RLRRLLLLRRRRRL treeSlab2RLRRLLLLRRRRRR
theorem validSlab2RLRRLLLLRRRRR : check treeSlab2RLRRLLLLRRRRR ⟨625000000,750000000,812500000,875000000,312500000,375000000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRRRL,validSlab2RLRRLLLLRRRRRR⟩

def treeSlab2RLRRLLLLRRRR : Tree := .branch .j treeSlab2RLRRLLLLRRRRL treeSlab2RLRRLLLLRRRRR
theorem validSlab2RLRRLLLLRRRR : check treeSlab2RLRRLLLLRRRR ⟨625000000,750000000,812500000,875000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRRL,validSlab2RLRRLLLLRRRRR⟩

def treeSlab2RLRRLLLLRRR : Tree := .branch .a treeSlab2RLRRLLLLRRRL treeSlab2RLRRLLLLRRRR
theorem validSlab2RLRRLLLLRRR : check treeSlab2RLRRLLLLRRR ⟨625000000,750000000,812500000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRL,validSlab2RLRRLLLLRRRR⟩

def treeSlab2RLRRLLLLRR : Tree := .branch .h treeSlab2RLRRLLLLRRL treeSlab2RLRRLLLLRRR
theorem validSlab2RLRRLLLLRR : check treeSlab2RLRRLLLLRR ⟨625000000,750000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRL,validSlab2RLRRLLLLRRR⟩

def treeSlab2RLRRLLLLR : Tree := .branch .b treeSlab2RLRRLLLLRL treeSlab2RLRRLLLLRR
theorem validSlab2RLRRLLLLR : check treeSlab2RLRRLLLLR ⟨500000000,750000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRL,validSlab2RLRRLLLLRR⟩

def treeSlab2RLRRLLLL : Tree := .branch .j treeSlab2RLRRLLLLL treeSlab2RLRRLLLLR
theorem validSlab2RLRRLLLL : check treeSlab2RLRRLLLL ⟨500000000,750000000,750000000,875000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLL,validSlab2RLRRLLLLR⟩

def treeSlab2RLRRLLLRRLLL : Tree := .branch .j treeSlab2RLRRLLLRRLLLL treeSlab2RLRRLLLRRLLLR
theorem validSlab2RLRRLLLRRLLL : check treeSlab2RLRRLLLRRLLL ⟨500000000,625000000,750000000,812500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRLLLL,validSlab2RLRRLLLRRLLLR⟩

def treeSlab2RLRRLLLRRLL : Tree := .branch .a treeSlab2RLRRLLLRRLLL treeSlab2RLRRLLLRRLLR
theorem validSlab2RLRRLLLRRLL : check treeSlab2RLRRLLLRRLL ⟨500000000,625000000,750000000,812500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRLLL,validSlab2RLRRLLLRRLLR⟩

def treeSlab2RLRRLLLRRL : Tree := .branch .h treeSlab2RLRRLLLRRLL treeSlab2RLRRLLLRRLR
theorem validSlab2RLRRLLLRRL : check treeSlab2RLRRLLLRRL ⟨500000000,625000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRLL,validSlab2RLRRLLLRRLR⟩

def treeSlab2RLRRLLLRRRLLR : Tree := .branch .b treeSlab2RLRRLLLRRRLLRL treeSlab2RLRRLLLRRRLLRR
theorem validSlab2RLRRLLLRRRLLR : check treeSlab2RLRRLLLRRRLLR ⟨625000000,750000000,750000000,812500000,375000000,437500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRRLLRL,validSlab2RLRRLLLRRRLLRR⟩

def treeSlab2RLRRLLLRRRLL : Tree := .branch .j treeSlab2RLRRLLLRRRLLL treeSlab2RLRRLLLRRRLLR
theorem validSlab2RLRRLLLRRRLL : check treeSlab2RLRRLLLRRRLL ⟨625000000,750000000,750000000,812500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRRLLL,validSlab2RLRRLLLRRRLLR⟩

def treeSlab2RLRRLLLRRRL : Tree := .branch .a treeSlab2RLRRLLLRRRLL treeSlab2RLRRLLLRRRLR
theorem validSlab2RLRRLLLRRRL : check treeSlab2RLRRLLLRRRL ⟨625000000,750000000,750000000,812500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRRLL,validSlab2RLRRLLLRRRLR⟩

def treeSlab2RLRRLLLRRR : Tree := .branch .h treeSlab2RLRRLLLRRRL treeSlab2RLRRLLLRRRR
theorem validSlab2RLRRLLLRRR : check treeSlab2RLRRLLLRRR ⟨625000000,750000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRRL,validSlab2RLRRLLLRRRR⟩

def treeSlab2RLRRLLLRR : Tree := .branch .b treeSlab2RLRRLLLRRL treeSlab2RLRRLLLRRR
theorem validSlab2RLRRLLLRR : check treeSlab2RLRRLLLRR ⟨500000000,750000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRL,validSlab2RLRRLLLRRR⟩

def treeSlab2RLRRLLLR : Tree := .branch .j treeSlab2RLRRLLLRL treeSlab2RLRRLLLRR
theorem validSlab2RLRRLLLR : check treeSlab2RLRRLLLR ⟨500000000,750000000,750000000,875000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRL,validSlab2RLRRLLLRR⟩

def treeSlab2RLRRLLL : Tree := .branch .a treeSlab2RLRRLLLL treeSlab2RLRRLLLR
theorem validSlab2RLRRLLL : check treeSlab2RLRRLLL ⟨500000000,750000000,750000000,875000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLL,validSlab2RLRRLLLR⟩

def treeSlab2RLRRLLRLRLLLR : Tree := .branch .b treeSlab2RLRRLLRLRLLLRL treeSlab2RLRRLLRLRLLLRR
theorem validSlab2RLRRLLRLRLLLR : check treeSlab2RLRRLLRLRLLLR ⟨500000000,625000000,875000000,937500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRLLLRL,validSlab2RLRRLLRLRLLLRR⟩

def treeSlab2RLRRLLRLRLLL : Tree := .branch .j treeSlab2RLRRLLRLRLLLL treeSlab2RLRRLLRLRLLLR
theorem validSlab2RLRRLLRLRLLL : check treeSlab2RLRRLLRLRLLL ⟨500000000,625000000,875000000,937500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRLLLL,validSlab2RLRRLLRLRLLLR⟩

def treeSlab2RLRRLLRLRLL : Tree := .branch .a treeSlab2RLRRLLRLRLLL treeSlab2RLRRLLRLRLLR
theorem validSlab2RLRRLLRLRLL : check treeSlab2RLRRLLRLRLL ⟨500000000,625000000,875000000,937500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRLLL,validSlab2RLRRLLRLRLLR⟩

def treeSlab2RLRRLLRLRL : Tree := .branch .h treeSlab2RLRRLLRLRLL treeSlab2RLRRLLRLRLR
theorem validSlab2RLRRLLRLRL : check treeSlab2RLRRLLRLRL ⟨500000000,625000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRLL,validSlab2RLRRLLRLRLR⟩

def treeSlab2RLRRLLRLRRLLRLLL : Tree := .branch .j treeSlab2RLRRLLRLRRLLRLLLL treeSlab2RLRRLLRLRRLLRLLLR
theorem validSlab2RLRRLLRLRRLLRLLL : check treeSlab2RLRRLLRLRRLLRLLL ⟨625000000,687500000,875000000,906250000,250000000,281250000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLRLLLL,validSlab2RLRRLLRLRRLLRLLLR⟩

def treeSlab2RLRRLLRLRRLLRLL : Tree := .branch .a treeSlab2RLRRLLRLRRLLRLLL treeSlab2RLRRLLRLRRLLRLLR
theorem validSlab2RLRRLLRLRRLLRLL : check treeSlab2RLRRLLRLRRLLRLL ⟨625000000,687500000,875000000,906250000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLRLLL,validSlab2RLRRLLRLRRLLRLLR⟩

def treeSlab2RLRRLLRLRRLLRL : Tree := .branch .h treeSlab2RLRRLLRLRRLLRLL treeSlab2RLRRLLRLRRLLRLR
theorem validSlab2RLRRLLRLRRLLRL : check treeSlab2RLRRLLRLRRLLRL ⟨625000000,687500000,875000000,937500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLRLL,validSlab2RLRRLLRLRRLLRLR⟩

def treeSlab2RLRRLLRLRRLLRRL : Tree := .branch .a treeSlab2RLRRLLRLRRLLRRLL treeSlab2RLRRLLRLRRLLRRLR
theorem validSlab2RLRRLLRLRRLLRRL : check treeSlab2RLRRLLRLRRLLRRL ⟨687500000,750000000,875000000,906250000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLRRLL,validSlab2RLRRLLRLRRLLRRLR⟩

def treeSlab2RLRRLLRLRRLLRR : Tree := .branch .h treeSlab2RLRRLLRLRRLLRRL treeSlab2RLRRLLRLRRLLRRR
theorem validSlab2RLRRLLRLRRLLRR : check treeSlab2RLRRLLRLRRLLRR ⟨687500000,750000000,875000000,937500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLRRL,validSlab2RLRRLLRLRRLLRRR⟩

def treeSlab2RLRRLLRLRRLLR : Tree := .branch .b treeSlab2RLRRLLRLRRLLRL treeSlab2RLRRLLRLRRLLRR
theorem validSlab2RLRRLLRLRRLLR : check treeSlab2RLRRLLRLRRLLR ⟨625000000,750000000,875000000,937500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLRL,validSlab2RLRRLLRLRRLLRR⟩

def treeSlab2RLRRLLRLRRLL : Tree := .branch .j treeSlab2RLRRLLRLRRLLL treeSlab2RLRRLLRLRRLLR
theorem validSlab2RLRRLLRLRRLL : check treeSlab2RLRRLLRLRRLL ⟨625000000,750000000,875000000,937500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLLL,validSlab2RLRRLLRLRRLLR⟩

def treeSlab2RLRRLLRLRRL : Tree := .branch .a treeSlab2RLRRLLRLRRLL treeSlab2RLRRLLRLRRLR
theorem validSlab2RLRRLLRLRRL : check treeSlab2RLRRLLRLRRL ⟨625000000,750000000,875000000,937500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLL,validSlab2RLRRLLRLRRLR⟩

def treeSlab2RLRRLLRLRRR : Tree := .branch .a treeSlab2RLRRLLRLRRRL treeSlab2RLRRLLRLRRRR
theorem validSlab2RLRRLLRLRRR : check treeSlab2RLRRLLRLRRR ⟨625000000,750000000,937500000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRRL,validSlab2RLRRLLRLRRRR⟩

def treeSlab2RLRRLLRLRR : Tree := .branch .h treeSlab2RLRRLLRLRRL treeSlab2RLRRLLRLRRR
theorem validSlab2RLRRLLRLRR : check treeSlab2RLRRLLRLRR ⟨625000000,750000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRL,validSlab2RLRRLLRLRRR⟩

def treeSlab2RLRRLLRLR : Tree := .branch .b treeSlab2RLRRLLRLRL treeSlab2RLRRLLRLRR
theorem validSlab2RLRRLLRLR : check treeSlab2RLRRLLRLR ⟨500000000,750000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRL,validSlab2RLRRLLRLRR⟩

def treeSlab2RLRRLLRL : Tree := .branch .j treeSlab2RLRRLLRLL treeSlab2RLRRLLRLR
theorem validSlab2RLRRLLRL : check treeSlab2RLRRLLRL ⟨500000000,750000000,875000000,1000000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLL,validSlab2RLRRLLRLR⟩

def treeSlab2RLRRLLR : Tree := .branch .a treeSlab2RLRRLLRL treeSlab2RLRRLLRR
theorem validSlab2RLRRLLR : check treeSlab2RLRRLLR ⟨500000000,750000000,875000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRL,validSlab2RLRRLLRR⟩

def treeSlab2RLRRLL : Tree := .branch .h treeSlab2RLRRLLL treeSlab2RLRRLLR
theorem validSlab2RLRRLL : check treeSlab2RLRRLL ⟨500000000,750000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLL,validSlab2RLRRLLR⟩

def treeSlab2RLRRLRLLRLLL : Tree := .branch .j treeSlab2RLRRLRLLRLLLL treeSlab2RLRRLRLLRLLLR
theorem validSlab2RLRRLRLLRLLL : check treeSlab2RLRRLRLLRLLL ⟨750000000,875000000,750000000,812500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLLLL,validSlab2RLRRLRLLRLLLR⟩

def treeSlab2RLRRLRLLRLL : Tree := .branch .a treeSlab2RLRRLRLLRLLL treeSlab2RLRRLRLLRLLR
theorem validSlab2RLRRLRLLRLL : check treeSlab2RLRRLRLLRLL ⟨750000000,875000000,750000000,812500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLLL,validSlab2RLRRLRLLRLLR⟩

def treeSlab2RLRRLRLLRLRLR : Tree := .branch .b treeSlab2RLRRLRLLRLRLRL treeSlab2RLRRLRLLRLRLRR
theorem validSlab2RLRRLRLLRLRLR : check treeSlab2RLRRLRLLRLRLR ⟨750000000,875000000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLRLRL,validSlab2RLRRLRLLRLRLRR⟩

def treeSlab2RLRRLRLLRLRL : Tree := .branch .j treeSlab2RLRRLRLLRLRLL treeSlab2RLRRLRLLRLRLR
theorem validSlab2RLRRLRLLRLRL : check treeSlab2RLRRLRLLRLRL ⟨750000000,875000000,812500000,875000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLRLL,validSlab2RLRRLRLLRLRLR⟩

def treeSlab2RLRRLRLLRLR : Tree := .branch .a treeSlab2RLRRLRLLRLRL treeSlab2RLRRLRLLRLRR
theorem validSlab2RLRRLRLLRLR : check treeSlab2RLRRLRLLRLR ⟨750000000,875000000,812500000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLRL,validSlab2RLRRLRLLRLRR⟩

def treeSlab2RLRRLRLLRL : Tree := .branch .h treeSlab2RLRRLRLLRLL treeSlab2RLRRLRLLRLR
theorem validSlab2RLRRLRLLRL : check treeSlab2RLRRLRLLRL ⟨750000000,875000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLL,validSlab2RLRRLRLLRLR⟩

def treeSlab2RLRRLRLLR : Tree := .branch .b treeSlab2RLRRLRLLRL treeSlab2RLRRLRLLRR
theorem validSlab2RLRRLRLLR : check treeSlab2RLRRLRLLR ⟨750000000,1000000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRL,validSlab2RLRRLRLLRR⟩

def treeSlab2RLRRLRLL : Tree := .branch .j treeSlab2RLRRLRLLL treeSlab2RLRRLRLLR
theorem validSlab2RLRRLRLL : check treeSlab2RLRRLRLL ⟨750000000,1000000000,750000000,875000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLL,validSlab2RLRRLRLLR⟩

def treeSlab2RLRRLRLRRL : Tree := .branch .h treeSlab2RLRRLRLRRLL treeSlab2RLRRLRLRRLR
theorem validSlab2RLRRLRLRRL : check treeSlab2RLRRLRLRRL ⟨750000000,875000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLRRLL,validSlab2RLRRLRLRRLR⟩

def treeSlab2RLRRLRLRR : Tree := .branch .b treeSlab2RLRRLRLRRL treeSlab2RLRRLRLRRR
theorem validSlab2RLRRLRLRR : check treeSlab2RLRRLRLRR ⟨750000000,1000000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLRRL,validSlab2RLRRLRLRRR⟩

def treeSlab2RLRRLRLR : Tree := .branch .j treeSlab2RLRRLRLRL treeSlab2RLRRLRLRR
theorem validSlab2RLRRLRLR : check treeSlab2RLRRLRLR ⟨750000000,1000000000,750000000,875000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLRL,validSlab2RLRRLRLRR⟩

def treeSlab2RLRRLRL : Tree := .branch .a treeSlab2RLRRLRLL treeSlab2RLRRLRLR
theorem validSlab2RLRRLRL : check treeSlab2RLRRLRL ⟨750000000,1000000000,750000000,875000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLL,validSlab2RLRRLRLR⟩

def treeSlab2RLRRLRRLRLLLRL : Tree := .branch .h treeSlab2RLRRLRRLRLLLRLL treeSlab2RLRRLRRLRLLLRLR
theorem validSlab2RLRRLRRLRLLLRL : check treeSlab2RLRRLRRLRLLLRL ⟨750000000,812500000,875000000,937500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLLLRLL,validSlab2RLRRLRRLRLLLRLR⟩

def treeSlab2RLRRLRRLRLLLR : Tree := .branch .b treeSlab2RLRRLRRLRLLLRL treeSlab2RLRRLRRLRLLLRR
theorem validSlab2RLRRLRRLRLLLR : check treeSlab2RLRRLRRLRLLLR ⟨750000000,875000000,875000000,937500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLLLRL,validSlab2RLRRLRRLRLLLRR⟩

def treeSlab2RLRRLRRLRLLL : Tree := .branch .j treeSlab2RLRRLRRLRLLLL treeSlab2RLRRLRRLRLLLR
theorem validSlab2RLRRLRRLRLLL : check treeSlab2RLRRLRRLRLLL ⟨750000000,875000000,875000000,937500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLLLL,validSlab2RLRRLRRLRLLLR⟩

def treeSlab2RLRRLRRLRLL : Tree := .branch .a treeSlab2RLRRLRRLRLLL treeSlab2RLRRLRRLRLLR
theorem validSlab2RLRRLRRLRLL : check treeSlab2RLRRLRRLRLL ⟨750000000,875000000,875000000,937500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLLL,validSlab2RLRRLRRLRLLR⟩

def treeSlab2RLRRLRRLRLRL : Tree := .branch .j treeSlab2RLRRLRRLRLRLL treeSlab2RLRRLRRLRLRLR
theorem validSlab2RLRRLRRLRLRL : check treeSlab2RLRRLRRLRLRL ⟨750000000,875000000,937500000,1000000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLRLL,validSlab2RLRRLRRLRLRLR⟩

def treeSlab2RLRRLRRLRLR : Tree := .branch .a treeSlab2RLRRLRRLRLRL treeSlab2RLRRLRRLRLRR
theorem validSlab2RLRRLRRLRLR : check treeSlab2RLRRLRRLRLR ⟨750000000,875000000,937500000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLRL,validSlab2RLRRLRRLRLRR⟩

def treeSlab2RLRRLRRLRL : Tree := .branch .h treeSlab2RLRRLRRLRLL treeSlab2RLRRLRRLRLR
theorem validSlab2RLRRLRRLRL : check treeSlab2RLRRLRRLRL ⟨750000000,875000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLL,validSlab2RLRRLRRLRLR⟩

def treeSlab2RLRRLRRLR : Tree := .branch .b treeSlab2RLRRLRRLRL treeSlab2RLRRLRRLRR
theorem validSlab2RLRRLRRLR : check treeSlab2RLRRLRRLR ⟨750000000,1000000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRL,validSlab2RLRRLRRLRR⟩

def treeSlab2RLRRLRRL : Tree := .branch .j treeSlab2RLRRLRRLL treeSlab2RLRRLRRLR
theorem validSlab2RLRRLRRL : check treeSlab2RLRRLRRL ⟨750000000,1000000000,875000000,1000000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLL,validSlab2RLRRLRRLR⟩

def treeSlab2RLRRLRRRR : Tree := .branch .b treeSlab2RLRRLRRRRL treeSlab2RLRRLRRRRR
theorem validSlab2RLRRLRRRR : check treeSlab2RLRRLRRRR ⟨750000000,1000000000,875000000,1000000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRRRL,validSlab2RLRRLRRRRR⟩

def treeSlab2RLRRLRRR : Tree := .branch .j treeSlab2RLRRLRRRL treeSlab2RLRRLRRRR
theorem validSlab2RLRRLRRR : check treeSlab2RLRRLRRR ⟨750000000,1000000000,875000000,1000000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRRL,validSlab2RLRRLRRRR⟩

def treeSlab2RLRRLRR : Tree := .branch .a treeSlab2RLRRLRRL treeSlab2RLRRLRRR
theorem validSlab2RLRRLRR : check treeSlab2RLRRLRR ⟨750000000,1000000000,875000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRL,validSlab2RLRRLRRR⟩

def treeSlab2RLRRLR : Tree := .branch .h treeSlab2RLRRLRL treeSlab2RLRRLRR
theorem validSlab2RLRRLR : check treeSlab2RLRRLR ⟨750000000,1000000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRL,validSlab2RLRRLRR⟩

def treeSlab2RLRRL : Tree := .branch .b treeSlab2RLRRLL treeSlab2RLRRLR
theorem validSlab2RLRRL : check treeSlab2RLRRL ⟨500000000,1000000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLL,validSlab2RLRRLR⟩

def treeSlab2RLRRRLLLL : Tree := .branch .h treeSlab2RLRRRLLLLL treeSlab2RLRRRLLLLR
theorem validSlab2RLRRRLLLL : check treeSlab2RLRRRLLLL ⟨500000000,625000000,750000000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLLL,validSlab2RLRRRLLLLR⟩

def treeSlab2RLRRRLLLRLLR : Tree := .branch .h treeSlab2RLRRRLLLRLLRL treeSlab2RLRRRLLLRLLRR
theorem validSlab2RLRRRLLLRLLR : check treeSlab2RLRRRLLLRLLR ⟨687500000,750000000,750000000,812500000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRLLRL,validSlab2RLRRRLLLRLLRR⟩

def treeSlab2RLRRRLLLRLL : Tree := .branch .b treeSlab2RLRRRLLLRLLL treeSlab2RLRRRLLLRLLR
theorem validSlab2RLRRRLLLRLL : check treeSlab2RLRRRLLLRLL ⟨625000000,750000000,750000000,812500000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRLLL,validSlab2RLRRRLLLRLLR⟩

def treeSlab2RLRRRLLLRLRLR : Tree := .branch .h treeSlab2RLRRRLLLRLRLRL treeSlab2RLRRRLLLRLRLRR
theorem validSlab2RLRRRLLLRLRLR : check treeSlab2RLRRRLLLRLRLR ⟨687500000,750000000,750000000,812500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRLRLRL,validSlab2RLRRRLLLRLRLRR⟩

def treeSlab2RLRRRLLLRLRL : Tree := .branch .b treeSlab2RLRRRLLLRLRLL treeSlab2RLRRRLLLRLRLR
theorem validSlab2RLRRRLLLRLRL : check treeSlab2RLRRRLLLRLRL ⟨625000000,750000000,750000000,812500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRLRLL,validSlab2RLRRRLLLRLRLR⟩

def treeSlab2RLRRRLLLRLR : Tree := .branch .j treeSlab2RLRRRLLLRLRL treeSlab2RLRRRLLLRLRR
theorem validSlab2RLRRRLLLRLR : check treeSlab2RLRRRLLLRLR ⟨625000000,750000000,750000000,812500000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRLRL,validSlab2RLRRRLLLRLRR⟩

def treeSlab2RLRRRLLLRL : Tree := .branch .a treeSlab2RLRRRLLLRLL treeSlab2RLRRRLLLRLR
theorem validSlab2RLRRRLLLRL : check treeSlab2RLRRRLLLRL ⟨625000000,750000000,750000000,812500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRLL,validSlab2RLRRRLLLRLR⟩

def treeSlab2RLRRRLLLRRLRL : Tree := .branch .a treeSlab2RLRRRLLLRRLRLL treeSlab2RLRRRLLLRRLRLR
theorem validSlab2RLRRRLLLRRLRL : check treeSlab2RLRRRLLLRRLRL ⟨687500000,750000000,812500000,843750000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRLRLL,validSlab2RLRRRLLLRRLRLR⟩

def treeSlab2RLRRRLLLRRLRR : Tree := .branch .a treeSlab2RLRRRLLLRRLRRL treeSlab2RLRRRLLLRRLRRR
theorem validSlab2RLRRRLLLRRLRR : check treeSlab2RLRRRLLLRRLRR ⟨687500000,750000000,843750000,875000000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRLRRL,validSlab2RLRRRLLLRRLRRR⟩

def treeSlab2RLRRRLLLRRLR : Tree := .branch .h treeSlab2RLRRRLLLRRLRL treeSlab2RLRRRLLLRRLRR
theorem validSlab2RLRRRLLLRRLR : check treeSlab2RLRRRLLLRRLR ⟨687500000,750000000,812500000,875000000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRLRL,validSlab2RLRRRLLLRRLRR⟩

def treeSlab2RLRRRLLLRRL : Tree := .branch .b treeSlab2RLRRRLLLRRLL treeSlab2RLRRRLLLRRLR
theorem validSlab2RLRRRLLLRRL : check treeSlab2RLRRRLLLRRL ⟨625000000,750000000,812500000,875000000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRLL,validSlab2RLRRRLLLRRLR⟩

def treeSlab2RLRRRLLLRRRLR : Tree := .branch .h treeSlab2RLRRRLLLRRRLRL treeSlab2RLRRRLLLRRRLRR
theorem validSlab2RLRRRLLLRRRLR : check treeSlab2RLRRRLLLRRRLR ⟨687500000,750000000,812500000,875000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRRLRL,validSlab2RLRRRLLLRRRLRR⟩

def treeSlab2RLRRRLLLRRRL : Tree := .branch .b treeSlab2RLRRRLLLRRRLL treeSlab2RLRRRLLLRRRLR
theorem validSlab2RLRRRLLLRRRL : check treeSlab2RLRRRLLLRRRL ⟨625000000,750000000,812500000,875000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRRLL,validSlab2RLRRRLLLRRRLR⟩

def treeSlab2RLRRRLLLRRR : Tree := .branch .j treeSlab2RLRRRLLLRRRL treeSlab2RLRRRLLLRRRR
theorem validSlab2RLRRRLLLRRR : check treeSlab2RLRRRLLLRRR ⟨625000000,750000000,812500000,875000000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRRL,validSlab2RLRRRLLLRRRR⟩

def treeSlab2RLRRRLLLRR : Tree := .branch .a treeSlab2RLRRRLLLRRL treeSlab2RLRRRLLLRRR
theorem validSlab2RLRRRLLLRR : check treeSlab2RLRRRLLLRR ⟨625000000,750000000,812500000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRL,validSlab2RLRRRLLLRRR⟩

def treeSlab2RLRRRLLLR : Tree := .branch .h treeSlab2RLRRRLLLRL treeSlab2RLRRRLLLRR
theorem validSlab2RLRRRLLLR : check treeSlab2RLRRRLLLR ⟨625000000,750000000,750000000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRL,validSlab2RLRRRLLLRR⟩

def treeSlab2RLRRRLLL : Tree := .branch .b treeSlab2RLRRRLLLL treeSlab2RLRRRLLLR
theorem validSlab2RLRRRLLL : check treeSlab2RLRRRLLL ⟨500000000,750000000,750000000,875000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLL,validSlab2RLRRRLLLR⟩

def treeSlab2RLRRRLLRLRL : Tree := .branch .a treeSlab2RLRRRLLRLRLL treeSlab2RLRRRLLRLRLR
theorem validSlab2RLRRRLLRLRL : check treeSlab2RLRRRLLRLRL ⟨625000000,750000000,750000000,812500000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLRLRLL,validSlab2RLRRRLLRLRLR⟩

def treeSlab2RLRRRLLRLR : Tree := .branch .h treeSlab2RLRRRLLRLRL treeSlab2RLRRRLLRLRR
theorem validSlab2RLRRRLLRLR : check treeSlab2RLRRRLLRLR ⟨625000000,750000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLRLRL,validSlab2RLRRRLLRLRR⟩

def treeSlab2RLRRRLLRL : Tree := .branch .b treeSlab2RLRRRLLRLL treeSlab2RLRRRLLRLR
theorem validSlab2RLRRRLLRL : check treeSlab2RLRRRLLRL ⟨500000000,750000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLRLL,validSlab2RLRRRLLRLR⟩

def treeSlab2RLRRRLLR : Tree := .branch .j treeSlab2RLRRRLLRL treeSlab2RLRRRLLRR
theorem validSlab2RLRRRLLR : check treeSlab2RLRRRLLR ⟨500000000,750000000,750000000,875000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLRL,validSlab2RLRRRLLRR⟩

def treeSlab2RLRRRLL : Tree := .branch .a treeSlab2RLRRRLLL treeSlab2RLRRRLLR
theorem validSlab2RLRRRLL : check treeSlab2RLRRRLL ⟨500000000,750000000,750000000,875000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLL,validSlab2RLRRRLLR⟩

def treeSlab2RLRRRLRLRLLRL : Tree := .branch .a treeSlab2RLRRRLRLRLLRLL treeSlab2RLRRRLRLRLLRLR
theorem validSlab2RLRRRLRLRLLRL : check treeSlab2RLRRRLRLRLLRL ⟨687500000,750000000,875000000,906250000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLRLLRLL,validSlab2RLRRRLRLRLLRLR⟩

def treeSlab2RLRRRLRLRLLR : Tree := .branch .h treeSlab2RLRRRLRLRLLRL treeSlab2RLRRRLRLRLLRR
theorem validSlab2RLRRRLRLRLLR : check treeSlab2RLRRRLRLRLLR ⟨687500000,750000000,875000000,937500000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLRLLRL,validSlab2RLRRRLRLRLLRR⟩

def treeSlab2RLRRRLRLRLL : Tree := .branch .b treeSlab2RLRRRLRLRLLL treeSlab2RLRRRLRLRLLR
theorem validSlab2RLRRRLRLRLL : check treeSlab2RLRRRLRLRLL ⟨625000000,750000000,875000000,937500000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLRLLL,validSlab2RLRRRLRLRLLR⟩

def treeSlab2RLRRRLRLRL : Tree := .branch .a treeSlab2RLRRRLRLRLL treeSlab2RLRRRLRLRLR
theorem validSlab2RLRRRLRLRL : check treeSlab2RLRRRLRLRL ⟨625000000,750000000,875000000,937500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLRLL,validSlab2RLRRRLRLRLR⟩

def treeSlab2RLRRRLRLR : Tree := .branch .h treeSlab2RLRRRLRLRL treeSlab2RLRRRLRLRR
theorem validSlab2RLRRRLRLR : check treeSlab2RLRRRLRLR ⟨625000000,750000000,875000000,1000000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLRL,validSlab2RLRRRLRLRR⟩

def treeSlab2RLRRRLRL : Tree := .branch .b treeSlab2RLRRRLRLL treeSlab2RLRRRLRLR
theorem validSlab2RLRRRLRL : check treeSlab2RLRRRLRL ⟨500000000,750000000,875000000,1000000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLL,validSlab2RLRRRLRLR⟩

def treeSlab2RLRRRLR : Tree := .branch .a treeSlab2RLRRRLRL treeSlab2RLRRRLRR
theorem validSlab2RLRRRLR : check treeSlab2RLRRRLR ⟨500000000,750000000,875000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRL,validSlab2RLRRRLRR⟩

def treeSlab2RLRRRL : Tree := .branch .h treeSlab2RLRRRLL treeSlab2RLRRRLR
theorem validSlab2RLRRRL : check treeSlab2RLRRRL ⟨500000000,750000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLL,validSlab2RLRRRLR⟩

def treeSlab2RLRRRRLLLLLL : Tree := .branch .h treeSlab2RLRRRRLLLLLLL treeSlab2RLRRRRLLLLLLR
theorem validSlab2RLRRRRLLLLLL : check treeSlab2RLRRRRLLLLLL ⟨750000000,812500000,750000000,812500000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLLLL,validSlab2RLRRRRLLLLLLR⟩

def treeSlab2RLRRRRLLLLL : Tree := .branch .b treeSlab2RLRRRRLLLLLL treeSlab2RLRRRRLLLLLR
theorem validSlab2RLRRRRLLLLL : check treeSlab2RLRRRRLLLLL ⟨750000000,875000000,750000000,812500000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLLL,validSlab2RLRRRRLLLLLR⟩

def treeSlab2RLRRRRLLLLRLL : Tree := .branch .h treeSlab2RLRRRRLLLLRLLL treeSlab2RLRRRRLLLLRLLR
theorem validSlab2RLRRRRLLLLRLL : check treeSlab2RLRRRRLLLLRLL ⟨750000000,812500000,750000000,812500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLRLLL,validSlab2RLRRRRLLLLRLLR⟩

def treeSlab2RLRRRRLLLLRL : Tree := .branch .b treeSlab2RLRRRRLLLLRLL treeSlab2RLRRRRLLLLRLR
theorem validSlab2RLRRRRLLLLRL : check treeSlab2RLRRRRLLLLRL ⟨750000000,875000000,750000000,812500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLRLL,validSlab2RLRRRRLLLLRLR⟩

def treeSlab2RLRRRRLLLLR : Tree := .branch .j treeSlab2RLRRRRLLLLRL treeSlab2RLRRRRLLLLRR
theorem validSlab2RLRRRRLLLLR : check treeSlab2RLRRRRLLLLR ⟨750000000,875000000,750000000,812500000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLRL,validSlab2RLRRRRLLLLRR⟩

def treeSlab2RLRRRRLLLL : Tree := .branch .a treeSlab2RLRRRRLLLLL treeSlab2RLRRRRLLLLR
theorem validSlab2RLRRRRLLLL : check treeSlab2RLRRRRLLLL ⟨750000000,875000000,750000000,812500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLL,validSlab2RLRRRRLLLLR⟩

def treeSlab2RLRRRRLLLRLL : Tree := .branch .h treeSlab2RLRRRRLLLRLLL treeSlab2RLRRRRLLLRLLR
theorem validSlab2RLRRRRLLLRLL : check treeSlab2RLRRRRLLLRLL ⟨750000000,812500000,812500000,875000000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRLLL,validSlab2RLRRRRLLLRLLR⟩

def treeSlab2RLRRRRLLLRL : Tree := .branch .b treeSlab2RLRRRRLLLRLL treeSlab2RLRRRRLLLRLR
theorem validSlab2RLRRRRLLLRL : check treeSlab2RLRRRRLLLRL ⟨750000000,875000000,812500000,875000000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRLL,validSlab2RLRRRRLLLRLR⟩

def treeSlab2RLRRRRLLLRRLL : Tree := .branch .h treeSlab2RLRRRRLLLRRLLL treeSlab2RLRRRRLLLRRLLR
theorem validSlab2RLRRRRLLLRRLL : check treeSlab2RLRRRRLLLRRLL ⟨750000000,812500000,812500000,875000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRRLLL,validSlab2RLRRRRLLLRRLLR⟩

def treeSlab2RLRRRRLLLRRL : Tree := .branch .b treeSlab2RLRRRRLLLRRLL treeSlab2RLRRRRLLLRRLR
theorem validSlab2RLRRRRLLLRRL : check treeSlab2RLRRRRLLLRRL ⟨750000000,875000000,812500000,875000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRRLL,validSlab2RLRRRRLLLRRLR⟩

def treeSlab2RLRRRRLLLRR : Tree := .branch .j treeSlab2RLRRRRLLLRRL treeSlab2RLRRRRLLLRRR
theorem validSlab2RLRRRRLLLRR : check treeSlab2RLRRRRLLLRR ⟨750000000,875000000,812500000,875000000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRRL,validSlab2RLRRRRLLLRRR⟩

def treeSlab2RLRRRRLLLR : Tree := .branch .a treeSlab2RLRRRRLLLRL treeSlab2RLRRRRLLLRR
theorem validSlab2RLRRRRLLLR : check treeSlab2RLRRRRLLLR ⟨750000000,875000000,812500000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRL,validSlab2RLRRRRLLLRR⟩

def treeSlab2RLRRRRLLL : Tree := .branch .h treeSlab2RLRRRRLLLL treeSlab2RLRRRRLLLR
theorem validSlab2RLRRRRLLL : check treeSlab2RLRRRRLLL ⟨750000000,875000000,750000000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLL,validSlab2RLRRRRLLLR⟩

def treeSlab2RLRRRRLLRR : Tree := .branch .a treeSlab2RLRRRRLLRRL treeSlab2RLRRRRLLRRR
theorem validSlab2RLRRRRLLRR : check treeSlab2RLRRRRLLRR ⟨875000000,1000000000,812500000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLRRL,validSlab2RLRRRRLLRRR⟩

def treeSlab2RLRRRRLLR : Tree := .branch .h treeSlab2RLRRRRLLRL treeSlab2RLRRRRLLRR
theorem validSlab2RLRRRRLLR : check treeSlab2RLRRRRLLR ⟨875000000,1000000000,750000000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLRL,validSlab2RLRRRRLLRR⟩

def treeSlab2RLRRRRLL : Tree := .branch .b treeSlab2RLRRRRLLL treeSlab2RLRRRRLLR
theorem validSlab2RLRRRRLL : check treeSlab2RLRRRRLL ⟨750000000,1000000000,750000000,875000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLL,validSlab2RLRRRRLLR⟩

def treeSlab2RLRRRRLRLLL : Tree := .branch .a treeSlab2RLRRRRLRLLLL treeSlab2RLRRRRLRLLLR
theorem validSlab2RLRRRRLRLLL : check treeSlab2RLRRRRLRLLL ⟨750000000,875000000,750000000,812500000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRLLLL,validSlab2RLRRRRLRLLLR⟩

def treeSlab2RLRRRRLRLL : Tree := .branch .h treeSlab2RLRRRRLRLLL treeSlab2RLRRRRLRLLR
theorem validSlab2RLRRRRLRLL : check treeSlab2RLRRRRLRLL ⟨750000000,875000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRLLL,validSlab2RLRRRRLRLLR⟩

def treeSlab2RLRRRRLRLR : Tree := .branch .h treeSlab2RLRRRRLRLRL treeSlab2RLRRRRLRLRR
theorem validSlab2RLRRRRLRLR : check treeSlab2RLRRRRLRLR ⟨875000000,1000000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRLRL,validSlab2RLRRRRLRLRR⟩

def treeSlab2RLRRRRLRL : Tree := .branch .b treeSlab2RLRRRRLRLL treeSlab2RLRRRRLRLR
theorem validSlab2RLRRRRLRL : check treeSlab2RLRRRRLRL ⟨750000000,1000000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRLL,validSlab2RLRRRRLRLR⟩

def treeSlab2RLRRRRLR : Tree := .branch .j treeSlab2RLRRRRLRL treeSlab2RLRRRRLRR
theorem validSlab2RLRRRRLR : check treeSlab2RLRRRRLR ⟨750000000,1000000000,750000000,875000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRL,validSlab2RLRRRRLRR⟩

def treeSlab2RLRRRRL : Tree := .branch .a treeSlab2RLRRRRLL treeSlab2RLRRRRLR
theorem validSlab2RLRRRRL : check treeSlab2RLRRRRL ⟨750000000,1000000000,750000000,875000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLL,validSlab2RLRRRRLR⟩

def treeSlab2RLRRRRRLLLLL : Tree := .branch .h treeSlab2RLRRRRRLLLLLL treeSlab2RLRRRRRLLLLLR
theorem validSlab2RLRRRRRLLLLL : check treeSlab2RLRRRRRLLLLL ⟨750000000,812500000,875000000,937500000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLLLLL,validSlab2RLRRRRRLLLLLR⟩

def treeSlab2RLRRRRRLLLL : Tree := .branch .b treeSlab2RLRRRRRLLLLL treeSlab2RLRRRRRLLLLR
theorem validSlab2RLRRRRRLLLL : check treeSlab2RLRRRRRLLLL ⟨750000000,875000000,875000000,937500000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLLLL,validSlab2RLRRRRRLLLLR⟩

def treeSlab2RLRRRRRLLLRL : Tree := .branch .b treeSlab2RLRRRRRLLLRLL treeSlab2RLRRRRRLLLRLR
theorem validSlab2RLRRRRRLLLRL : check treeSlab2RLRRRRRLLLRL ⟨750000000,875000000,875000000,937500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLLRLL,validSlab2RLRRRRRLLLRLR⟩

def treeSlab2RLRRRRRLLLR : Tree := .branch .j treeSlab2RLRRRRRLLLRL treeSlab2RLRRRRRLLLRR
theorem validSlab2RLRRRRRLLLR : check treeSlab2RLRRRRRLLLR ⟨750000000,875000000,875000000,937500000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLLRL,validSlab2RLRRRRRLLLRR⟩

def treeSlab2RLRRRRRLLL : Tree := .branch .a treeSlab2RLRRRRRLLLL treeSlab2RLRRRRRLLLR
theorem validSlab2RLRRRRRLLL : check treeSlab2RLRRRRRLLL ⟨750000000,875000000,875000000,937500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLLL,validSlab2RLRRRRRLLLR⟩

def treeSlab2RLRRRRRLLR : Tree := .branch .a treeSlab2RLRRRRRLLRL treeSlab2RLRRRRRLLRR
theorem validSlab2RLRRRRRLLR : check treeSlab2RLRRRRRLLR ⟨750000000,875000000,937500000,1000000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLRL,validSlab2RLRRRRRLLRR⟩

def treeSlab2RLRRRRRLL : Tree := .branch .h treeSlab2RLRRRRRLLL treeSlab2RLRRRRRLLR
theorem validSlab2RLRRRRRLL : check treeSlab2RLRRRRRLL ⟨750000000,875000000,875000000,1000000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLL,validSlab2RLRRRRRLLR⟩

def treeSlab2RLRRRRRLRL : Tree := .branch .a treeSlab2RLRRRRRLRLL treeSlab2RLRRRRRLRLR
theorem validSlab2RLRRRRRLRL : check treeSlab2RLRRRRRLRL ⟨875000000,1000000000,875000000,937500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLRLL,validSlab2RLRRRRRLRLR⟩

def treeSlab2RLRRRRRLR : Tree := .branch .h treeSlab2RLRRRRRLRL treeSlab2RLRRRRRLRR
theorem validSlab2RLRRRRRLR : check treeSlab2RLRRRRRLR ⟨875000000,1000000000,875000000,1000000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLRL,validSlab2RLRRRRRLRR⟩

def treeSlab2RLRRRRRL : Tree := .branch .b treeSlab2RLRRRRRLL treeSlab2RLRRRRRLR
theorem validSlab2RLRRRRRL : check treeSlab2RLRRRRRL ⟨750000000,1000000000,875000000,1000000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLL,validSlab2RLRRRRRLR⟩

def treeSlab2RLRRRRRRL : Tree := .branch .b treeSlab2RLRRRRRRLL treeSlab2RLRRRRRRLR
theorem validSlab2RLRRRRRRL : check treeSlab2RLRRRRRRL ⟨750000000,1000000000,875000000,1000000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRRLL,validSlab2RLRRRRRRLR⟩

def treeSlab2RLRRRRRR : Tree := .branch .j treeSlab2RLRRRRRRL treeSlab2RLRRRRRRR
theorem validSlab2RLRRRRRR : check treeSlab2RLRRRRRR ⟨750000000,1000000000,875000000,1000000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRRL,validSlab2RLRRRRRRR⟩

def treeSlab2RLRRRRR : Tree := .branch .a treeSlab2RLRRRRRL treeSlab2RLRRRRRR
theorem validSlab2RLRRRRR : check treeSlab2RLRRRRR ⟨750000000,1000000000,875000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRL,validSlab2RLRRRRRR⟩

def treeSlab2RLRRRR : Tree := .branch .h treeSlab2RLRRRRL treeSlab2RLRRRRR
theorem validSlab2RLRRRR : check treeSlab2RLRRRR ⟨750000000,1000000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRL,validSlab2RLRRRRR⟩

def treeSlab2RLRRR : Tree := .branch .b treeSlab2RLRRRL treeSlab2RLRRRR
theorem validSlab2RLRRR : check treeSlab2RLRRR ⟨500000000,1000000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRL,validSlab2RLRRRR⟩

def treeSlab2RLRR : Tree := .branch .j treeSlab2RLRRL treeSlab2RLRRR
theorem validSlab2RLRR : check treeSlab2RLRR ⟨500000000,1000000000,750000000,1000000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRL,validSlab2RLRRR⟩

def treeSlab2RLR : Tree := .branch .a treeSlab2RLRL treeSlab2RLRR
theorem validSlab2RLR : check treeSlab2RLR ⟨500000000,1000000000,750000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRL,validSlab2RLRR⟩

def treeSlab2RL : Tree := .branch .h treeSlab2RLL treeSlab2RLR
theorem validSlab2RL : check treeSlab2RL ⟨500000000,1000000000,500000000,1000000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLL,validSlab2RLR⟩

def treeSlab2RRLLLLLLR : Tree := .branch .b treeSlab2RRLLLLLLRL treeSlab2RRLLLLLLRR
theorem validSlab2RRLLLLLLR : check treeSlab2RRLLLLLLR ⟨500000000,750000000,500000000,625000000,500000000,625000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLLLRL,validSlab2RRLLLLLLRR⟩

def treeSlab2RRLLLLLL : Tree := .branch .j treeSlab2RRLLLLLLL treeSlab2RRLLLLLLR
theorem validSlab2RRLLLLLL : check treeSlab2RRLLLLLL ⟨500000000,750000000,500000000,625000000,500000000,625000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLLLL,validSlab2RRLLLLLLR⟩

def treeSlab2RRLLLLL : Tree := .branch .a treeSlab2RRLLLLLL treeSlab2RRLLLLLR
theorem validSlab2RRLLLLL : check treeSlab2RRLLLLL ⟨500000000,750000000,500000000,625000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLLL,validSlab2RRLLLLLR⟩

def treeSlab2RRLLLLRLRR : Tree := .branch .h treeSlab2RRLLLLRLRRL treeSlab2RRLLLLRLRRR
theorem validSlab2RRLLLLRLRR : check treeSlab2RRLLLLRLRR ⟨625000000,750000000,625000000,750000000,500000000,625000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRLRRL,validSlab2RRLLLLRLRRR⟩

def treeSlab2RRLLLLRLR : Tree := .branch .b treeSlab2RRLLLLRLRL treeSlab2RRLLLLRLRR
theorem validSlab2RRLLLLRLR : check treeSlab2RRLLLLRLR ⟨500000000,750000000,625000000,750000000,500000000,625000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRLRL,validSlab2RRLLLLRLRR⟩

def treeSlab2RRLLLLRL : Tree := .branch .j treeSlab2RRLLLLRLL treeSlab2RRLLLLRLR
theorem validSlab2RRLLLLRL : check treeSlab2RRLLLLRL ⟨500000000,750000000,625000000,750000000,500000000,625000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRLL,validSlab2RRLLLLRLR⟩

def treeSlab2RRLLLLR : Tree := .branch .a treeSlab2RRLLLLRL treeSlab2RRLLLLRR
theorem validSlab2RRLLLLR : check treeSlab2RRLLLLR ⟨500000000,750000000,625000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRL,validSlab2RRLLLLRR⟩

def treeSlab2RRLLLL : Tree := .branch .h treeSlab2RRLLLLL treeSlab2RRLLLLR
theorem validSlab2RRLLLL : check treeSlab2RRLLLL ⟨500000000,750000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLL,validSlab2RRLLLLR⟩

def treeSlab2RRLLLRL : Tree := .branch .a treeSlab2RRLLLRLL treeSlab2RRLLLRLR
theorem validSlab2RRLLLRL : check treeSlab2RRLLLRL ⟨750000000,1000000000,500000000,625000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLRLL,validSlab2RRLLLRLR⟩

def treeSlab2RRLLLRRL : Tree := .branch .j treeSlab2RRLLLRRLL treeSlab2RRLLLRRLR
theorem validSlab2RRLLLRRL : check treeSlab2RRLLLRRL ⟨750000000,1000000000,625000000,750000000,500000000,625000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLRRLL,validSlab2RRLLLRRLR⟩

def treeSlab2RRLLLRR : Tree := .branch .a treeSlab2RRLLLRRL treeSlab2RRLLLRRR
theorem validSlab2RRLLLRR : check treeSlab2RRLLLRR ⟨750000000,1000000000,625000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLRRL,validSlab2RRLLLRRR⟩

def treeSlab2RRLLLR : Tree := .branch .h treeSlab2RRLLLRL treeSlab2RRLLLRR
theorem validSlab2RRLLLR : check treeSlab2RRLLLR ⟨750000000,1000000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLRL,validSlab2RRLLLRR⟩

def treeSlab2RRLLL : Tree := .branch .b treeSlab2RRLLLL treeSlab2RRLLLR
theorem validSlab2RRLLL : check treeSlab2RRLLL ⟨500000000,1000000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLL,validSlab2RRLLLR⟩

def treeSlab2RRLLRR : Tree := .branch .h treeSlab2RRLLRRL treeSlab2RRLLRRR
theorem validSlab2RRLLRR : check treeSlab2RRLLRR ⟨750000000,1000000000,500000000,750000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLRRL,validSlab2RRLLRRR⟩

def treeSlab2RRLLR : Tree := .branch .b treeSlab2RRLLRL treeSlab2RRLLRR
theorem validSlab2RRLLR : check treeSlab2RRLLR ⟨500000000,1000000000,500000000,750000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLRL,validSlab2RRLLRR⟩

def treeSlab2RRLL : Tree := .branch .j treeSlab2RRLLL treeSlab2RRLLR
theorem validSlab2RRLL : check treeSlab2RRLL ⟨500000000,1000000000,500000000,750000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLL,validSlab2RRLLR⟩

def treeSlab2RRL : Tree := .branch .a treeSlab2RRLL treeSlab2RRLR
theorem validSlab2RRL : check treeSlab2RRL ⟨500000000,1000000000,500000000,750000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLL,validSlab2RRLR⟩

def treeSlab2RRRLLLL : Tree := .branch .a treeSlab2RRRLLLLL treeSlab2RRRLLLLR
theorem validSlab2RRRLLLL : check treeSlab2RRRLLLL ⟨500000000,750000000,750000000,875000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLLLLL,validSlab2RRRLLLLR⟩

def treeSlab2RRRLLL : Tree := .branch .h treeSlab2RRRLLLL treeSlab2RRRLLLR
theorem validSlab2RRRLLL : check treeSlab2RRRLLL ⟨500000000,750000000,750000000,1000000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLLLL,validSlab2RRRLLLR⟩

def treeSlab2RRRLLRL : Tree := .branch .a treeSlab2RRRLLRLL treeSlab2RRRLLRLR
theorem validSlab2RRRLLRL : check treeSlab2RRRLLRL ⟨750000000,1000000000,750000000,875000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLLRLL,validSlab2RRRLLRLR⟩

def treeSlab2RRRLLR : Tree := .branch .h treeSlab2RRRLLRL treeSlab2RRRLLRR
theorem validSlab2RRRLLR : check treeSlab2RRRLLR ⟨750000000,1000000000,750000000,1000000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLLRL,validSlab2RRRLLRR⟩

def treeSlab2RRRLL : Tree := .branch .b treeSlab2RRRLLL treeSlab2RRRLLR
theorem validSlab2RRRLL : check treeSlab2RRRLL ⟨500000000,1000000000,750000000,1000000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLLL,validSlab2RRRLLR⟩

def treeSlab2RRRLR : Tree := .branch .b treeSlab2RRRLRL treeSlab2RRRLRR
theorem validSlab2RRRLR : check treeSlab2RRRLR ⟨500000000,1000000000,750000000,1000000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLRL,validSlab2RRRLRR⟩

def treeSlab2RRRL : Tree := .branch .j treeSlab2RRRLL treeSlab2RRRLR
theorem validSlab2RRRL : check treeSlab2RRRL ⟨500000000,1000000000,750000000,1000000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLL,validSlab2RRRLR⟩

def treeSlab2RRR : Tree := .branch .a treeSlab2RRRL treeSlab2RRRR
theorem validSlab2RRR : check treeSlab2RRR ⟨500000000,1000000000,750000000,1000000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRL,validSlab2RRRR⟩

def treeSlab2RR : Tree := .branch .h treeSlab2RRL treeSlab2RRR
theorem validSlab2RR : check treeSlab2RR ⟨500000000,1000000000,500000000,1000000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRL,validSlab2RRR⟩

def treeSlab2R : Tree := .branch .a treeSlab2RL treeSlab2RR
theorem validSlab2R : check treeSlab2R ⟨500000000,1000000000,500000000,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RL,validSlab2RR⟩

def treeSlab2 : Tree := .branch .h treeSlab2L treeSlab2R
theorem validSlab2 : check treeSlab2 ⟨500000000,1000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2L,validSlab2R⟩

def treeSlab3LLLRLL : Tree := .branch .h treeSlab3LLLRLLL treeSlab3LLLRLLR
theorem validSlab3LLLRLL : check treeSlab3LLLRLL ⟨1000000000,1500000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRLLL,validSlab3LLLRLLR⟩

def treeSlab3LLLRL : Tree := .branch .b treeSlab3LLLRLL treeSlab3LLLRLR
theorem validSlab3LLLRL : check treeSlab3LLLRL ⟨1000000000,2000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRLL,validSlab3LLLRLR⟩

def treeSlab3LLLRRLR : Tree := .branch .a treeSlab3LLLRRLRL treeSlab3LLLRRLRR
theorem validSlab3LLLRRLR : check treeSlab3LLLRRLR ⟨1000000000,1500000000,125000000,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRRLRL,validSlab3LLLRRLRR⟩

def treeSlab3LLLRRL : Tree := .branch .h treeSlab3LLLRRLL treeSlab3LLLRRLR
theorem validSlab3LLLRRL : check treeSlab3LLLRRL ⟨1000000000,1500000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRRLL,validSlab3LLLRRLR⟩

def treeSlab3LLLRR : Tree := .branch .b treeSlab3LLLRRL treeSlab3LLLRRR
theorem validSlab3LLLRR : check treeSlab3LLLRR ⟨1000000000,2000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRRL,validSlab3LLLRRR⟩

def treeSlab3LLLR : Tree := .branch .j treeSlab3LLLRL treeSlab3LLLRR
theorem validSlab3LLLR : check treeSlab3LLLR ⟨1000000000,2000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRL,validSlab3LLLRR⟩

def treeSlab3LLL : Tree := .branch .a treeSlab3LLLL treeSlab3LLLR
theorem validSlab3LLL : check treeSlab3LLL ⟨1000000000,2000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLL,validSlab3LLLR⟩

def treeSlab3LLRL : Tree := .branch .b treeSlab3LLRLL treeSlab3LLRLR
theorem validSlab3LLRL : check treeSlab3LLRL ⟨1000000000,2000000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRLL,validSlab3LLRLR⟩

def treeSlab3LLRRLL : Tree := .branch .h treeSlab3LLRRLLL treeSlab3LLRRLLR
theorem validSlab3LLRRLL : check treeSlab3LLRRLL ⟨1000000000,1500000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRLLL,validSlab3LLRRLLR⟩

def treeSlab3LLRRLR : Tree := .branch .h treeSlab3LLRRLRL treeSlab3LLRRLRR
theorem validSlab3LLRRLR : check treeSlab3LLRRLR ⟨1500000000,2000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRLRL,validSlab3LLRRLRR⟩

def treeSlab3LLRRL : Tree := .branch .b treeSlab3LLRRLL treeSlab3LLRRLR
theorem validSlab3LLRRL : check treeSlab3LLRRL ⟨1000000000,2000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRLL,validSlab3LLRRLR⟩

def treeSlab3LLRRRLL : Tree := .branch .a treeSlab3LLRRRLLL treeSlab3LLRRRLLR
theorem validSlab3LLRRRLL : check treeSlab3LLRRRLL ⟨1000000000,1500000000,250000000,375000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRRLLL,validSlab3LLRRRLLR⟩

def treeSlab3LLRRRLR : Tree := .branch .a treeSlab3LLRRRLRL treeSlab3LLRRRLRR
theorem validSlab3LLRRRLR : check treeSlab3LLRRRLR ⟨1000000000,1500000000,375000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRRLRL,validSlab3LLRRRLRR⟩

def treeSlab3LLRRRL : Tree := .branch .h treeSlab3LLRRRLL treeSlab3LLRRRLR
theorem validSlab3LLRRRL : check treeSlab3LLRRRL ⟨1000000000,1500000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRRLL,validSlab3LLRRRLR⟩

def treeSlab3LLRRR : Tree := .branch .b treeSlab3LLRRRL treeSlab3LLRRRR
theorem validSlab3LLRRR : check treeSlab3LLRRR ⟨1000000000,2000000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRRL,validSlab3LLRRRR⟩

def treeSlab3LLRR : Tree := .branch .j treeSlab3LLRRL treeSlab3LLRRR
theorem validSlab3LLRR : check treeSlab3LLRR ⟨1000000000,2000000000,250000000,500000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRL,validSlab3LLRRR⟩

def treeSlab3LLR : Tree := .branch .a treeSlab3LLRL treeSlab3LLRR
theorem validSlab3LLR : check treeSlab3LLR ⟨1000000000,2000000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRL,validSlab3LLRR⟩

def treeSlab3LL : Tree := .branch .h treeSlab3LLL treeSlab3LLR
theorem validSlab3LL : check treeSlab3LL ⟨1000000000,2000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLL,validSlab3LLR⟩

def treeSlab3LRLLR : Tree := .branch .b treeSlab3LRLLRL treeSlab3LRLLRR
theorem validSlab3LRLLR : check treeSlab3LRLLR ⟨1000000000,2000000000,0,250000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRLLRL,validSlab3LRLLRR⟩

def treeSlab3LRLL : Tree := .branch .j treeSlab3LRLLL treeSlab3LRLLR
theorem validSlab3LRLL : check treeSlab3LRLL ⟨1000000000,2000000000,0,250000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRLLL,validSlab3LRLLR⟩

def treeSlab3LRL : Tree := .branch .a treeSlab3LRLL treeSlab3LRLR
theorem validSlab3LRL : check treeSlab3LRL ⟨1000000000,2000000000,0,250000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRLL,validSlab3LRLR⟩

def treeSlab3LRRLL : Tree := .branch .b treeSlab3LRRLLL treeSlab3LRRLLR
theorem validSlab3LRRLL : check treeSlab3LRRLL ⟨1000000000,2000000000,250000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRLLL,validSlab3LRRLLR⟩

def treeSlab3LRRLRL : Tree := .branch .h treeSlab3LRRLRLL treeSlab3LRRLRLR
theorem validSlab3LRRLRL : check treeSlab3LRRLRL ⟨1000000000,1500000000,250000000,500000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRLRLL,validSlab3LRRLRLR⟩

def treeSlab3LRRLR : Tree := .branch .b treeSlab3LRRLRL treeSlab3LRRLRR
theorem validSlab3LRRLR : check treeSlab3LRRLR ⟨1000000000,2000000000,250000000,500000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRLRL,validSlab3LRRLRR⟩

def treeSlab3LRRL : Tree := .branch .j treeSlab3LRRLL treeSlab3LRRLR
theorem validSlab3LRRL : check treeSlab3LRRL ⟨1000000000,2000000000,250000000,500000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRLL,validSlab3LRRLR⟩

def treeSlab3LRR : Tree := .branch .a treeSlab3LRRL treeSlab3LRRR
theorem validSlab3LRR : check treeSlab3LRR ⟨1000000000,2000000000,250000000,500000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRL,validSlab3LRRR⟩

def treeSlab3LR : Tree := .branch .h treeSlab3LRL treeSlab3LRR
theorem validSlab3LR : check treeSlab3LR ⟨1000000000,2000000000,0,500000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRL,validSlab3LRR⟩

def treeSlab3L : Tree := .branch .a treeSlab3LL treeSlab3LR
theorem validSlab3L : check treeSlab3L ⟨1000000000,2000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LL,validSlab3LR⟩

def treeSlab3RLLRLLL : Tree := .branch .a treeSlab3RLLRLLLL treeSlab3RLLRLLLR
theorem validSlab3RLLRLLL : check treeSlab3RLLRLLL ⟨1000000000,1500000000,500000000,625000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRLLLL,validSlab3RLLRLLLR⟩

def treeSlab3RLLRLLR : Tree := .branch .a treeSlab3RLLRLLRL treeSlab3RLLRLLRR
theorem validSlab3RLLRLLR : check treeSlab3RLLRLLR ⟨1000000000,1500000000,625000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRLLRL,validSlab3RLLRLLRR⟩

def treeSlab3RLLRLL : Tree := .branch .h treeSlab3RLLRLLL treeSlab3RLLRLLR
theorem validSlab3RLLRLL : check treeSlab3RLLRLL ⟨1000000000,1500000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRLLL,validSlab3RLLRLLR⟩

def treeSlab3RLLRL : Tree := .branch .b treeSlab3RLLRLL treeSlab3RLLRLR
theorem validSlab3RLLRL : check treeSlab3RLLRL ⟨1000000000,2000000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRLL,validSlab3RLLRLR⟩

def treeSlab3RLLRRLLR : Tree := .branch .j treeSlab3RLLRRLLRL treeSlab3RLLRRLLRR
theorem validSlab3RLLRRLLR : check treeSlab3RLLRRLLR ⟨1000000000,1500000000,500000000,625000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRLLRL,validSlab3RLLRRLLRR⟩

def treeSlab3RLLRRLL : Tree := .branch .a treeSlab3RLLRRLLL treeSlab3RLLRRLLR
theorem validSlab3RLLRRLL : check treeSlab3RLLRRLL ⟨1000000000,1500000000,500000000,625000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRLLL,validSlab3RLLRRLLR⟩

def treeSlab3RLLRRLRRL : Tree := .branch .b treeSlab3RLLRRLRRLL treeSlab3RLLRRLRRLR
theorem validSlab3RLLRRLRRL : check treeSlab3RLLRRLRRL ⟨1000000000,1500000000,625000000,750000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRLRRLL,validSlab3RLLRRLRRLR⟩

def treeSlab3RLLRRLRR : Tree := .branch .j treeSlab3RLLRRLRRL treeSlab3RLLRRLRRR
theorem validSlab3RLLRRLRR : check treeSlab3RLLRRLRR ⟨1000000000,1500000000,625000000,750000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRLRRL,validSlab3RLLRRLRRR⟩

def treeSlab3RLLRRLR : Tree := .branch .a treeSlab3RLLRRLRL treeSlab3RLLRRLRR
theorem validSlab3RLLRRLR : check treeSlab3RLLRRLR ⟨1000000000,1500000000,625000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRLRL,validSlab3RLLRRLRR⟩

def treeSlab3RLLRRL : Tree := .branch .h treeSlab3RLLRRLL treeSlab3RLLRRLR
theorem validSlab3RLLRRL : check treeSlab3RLLRRL ⟨1000000000,1500000000,500000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRLL,validSlab3RLLRRLR⟩

def treeSlab3RLLRR : Tree := .branch .b treeSlab3RLLRRL treeSlab3RLLRRR
theorem validSlab3RLLRR : check treeSlab3RLLRR ⟨1000000000,2000000000,500000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRRL,validSlab3RLLRRR⟩

def treeSlab3RLLR : Tree := .branch .j treeSlab3RLLRL treeSlab3RLLRR
theorem validSlab3RLLR : check treeSlab3RLLR ⟨1000000000,2000000000,500000000,750000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRL,validSlab3RLLRR⟩

def treeSlab3RLL : Tree := .branch .a treeSlab3RLLL treeSlab3RLLR
theorem validSlab3RLL : check treeSlab3RLL ⟨1000000000,2000000000,500000000,750000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLL,validSlab3RLLR⟩

def treeSlab3RLRRLLL : Tree := .branch .a treeSlab3RLRRLLLL treeSlab3RLRRLLLR
theorem validSlab3RLRRLLL : check treeSlab3RLRRLLL ⟨1000000000,1500000000,750000000,875000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRLLLL,validSlab3RLRRLLLR⟩

def treeSlab3RLRRLLR : Tree := .branch .a treeSlab3RLRRLLRL treeSlab3RLRRLLRR
theorem validSlab3RLRRLLR : check treeSlab3RLRRLLR ⟨1000000000,1500000000,875000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRLLRL,validSlab3RLRRLLRR⟩

def treeSlab3RLRRLL : Tree := .branch .h treeSlab3RLRRLLL treeSlab3RLRRLLR
theorem validSlab3RLRRLL : check treeSlab3RLRRLL ⟨1000000000,1500000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRLLL,validSlab3RLRRLLR⟩

def treeSlab3RLRRL : Tree := .branch .b treeSlab3RLRRLL treeSlab3RLRRLR
theorem validSlab3RLRRL : check treeSlab3RLRRL ⟨1000000000,2000000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRLL,validSlab3RLRRLR⟩

def treeSlab3RLRRRLLRLL : Tree := .branch .h treeSlab3RLRRRLLRLLL treeSlab3RLRRRLLRLLR
theorem validSlab3RLRRRLLRLL : check treeSlab3RLRRRLLRLL ⟨1000000000,1250000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLLRLLL,validSlab3RLRRRLLRLLR⟩

def treeSlab3RLRRRLLRL : Tree := .branch .b treeSlab3RLRRRLLRLL treeSlab3RLRRRLLRLR
theorem validSlab3RLRRRLLRL : check treeSlab3RLRRRLLRL ⟨1000000000,1500000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLLRLL,validSlab3RLRRRLLRLR⟩

def treeSlab3RLRRRLLR : Tree := .branch .j treeSlab3RLRRRLLRL treeSlab3RLRRRLLRR
theorem validSlab3RLRRRLLR : check treeSlab3RLRRRLLR ⟨1000000000,1500000000,750000000,875000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLLRL,validSlab3RLRRRLLRR⟩

def treeSlab3RLRRRLL : Tree := .branch .a treeSlab3RLRRRLLL treeSlab3RLRRRLLR
theorem validSlab3RLRRRLL : check treeSlab3RLRRRLL ⟨1000000000,1500000000,750000000,875000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLLL,validSlab3RLRRRLLR⟩

def treeSlab3RLRRRLRRLL : Tree := .branch .h treeSlab3RLRRRLRRLLL treeSlab3RLRRRLRRLLR
theorem validSlab3RLRRRLRRLL : check treeSlab3RLRRRLRRLL ⟨1000000000,1250000000,875000000,1000000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLRRLLL,validSlab3RLRRRLRRLLR⟩

def treeSlab3RLRRRLRRL : Tree := .branch .b treeSlab3RLRRRLRRLL treeSlab3RLRRRLRRLR
theorem validSlab3RLRRRLRRL : check treeSlab3RLRRRLRRL ⟨1000000000,1500000000,875000000,1000000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLRRLL,validSlab3RLRRRLRRLR⟩

def treeSlab3RLRRRLRR : Tree := .branch .j treeSlab3RLRRRLRRL treeSlab3RLRRRLRRR
theorem validSlab3RLRRRLRR : check treeSlab3RLRRRLRR ⟨1000000000,1500000000,875000000,1000000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLRRL,validSlab3RLRRRLRRR⟩

def treeSlab3RLRRRLR : Tree := .branch .a treeSlab3RLRRRLRL treeSlab3RLRRRLRR
theorem validSlab3RLRRRLR : check treeSlab3RLRRRLR ⟨1000000000,1500000000,875000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLRL,validSlab3RLRRRLRR⟩

def treeSlab3RLRRRL : Tree := .branch .h treeSlab3RLRRRLL treeSlab3RLRRRLR
theorem validSlab3RLRRRL : check treeSlab3RLRRRL ⟨1000000000,1500000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLL,validSlab3RLRRRLR⟩

def treeSlab3RLRRR : Tree := .branch .b treeSlab3RLRRRL treeSlab3RLRRRR
theorem validSlab3RLRRR : check treeSlab3RLRRR ⟨1000000000,2000000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRL,validSlab3RLRRRR⟩

def treeSlab3RLRR : Tree := .branch .j treeSlab3RLRRL treeSlab3RLRRR
theorem validSlab3RLRR : check treeSlab3RLRR ⟨1000000000,2000000000,750000000,1000000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRL,validSlab3RLRRR⟩

def treeSlab3RLR : Tree := .branch .a treeSlab3RLRL treeSlab3RLRR
theorem validSlab3RLR : check treeSlab3RLR ⟨1000000000,2000000000,750000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRL,validSlab3RLRR⟩

def treeSlab3RL : Tree := .branch .h treeSlab3RLL treeSlab3RLR
theorem validSlab3RL : check treeSlab3RL ⟨1000000000,2000000000,500000000,1000000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLL,validSlab3RLR⟩

def treeSlab3RRLLLL : Tree := .branch .h treeSlab3RRLLLLL treeSlab3RRLLLLR
theorem validSlab3RRLLLL : check treeSlab3RRLLLL ⟨1000000000,1500000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRLLLLL,validSlab3RRLLLLR⟩

def treeSlab3RRLLL : Tree := .branch .b treeSlab3RRLLLL treeSlab3RRLLLR
theorem validSlab3RRLLL : check treeSlab3RRLLL ⟨1000000000,2000000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRLLLL,validSlab3RRLLLR⟩

def treeSlab3RRLLRL : Tree := .branch .h treeSlab3RRLLRLL treeSlab3RRLLRLR
theorem validSlab3RRLLRL : check treeSlab3RRLLRL ⟨1000000000,1500000000,500000000,750000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRLLRLL,validSlab3RRLLRLR⟩

def treeSlab3RRLLR : Tree := .branch .b treeSlab3RRLLRL treeSlab3RRLLRR
theorem validSlab3RRLLR : check treeSlab3RRLLR ⟨1000000000,2000000000,500000000,750000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRLLRL,validSlab3RRLLRR⟩

def treeSlab3RRLL : Tree := .branch .j treeSlab3RRLLL treeSlab3RRLLR
theorem validSlab3RRLL : check treeSlab3RRLL ⟨1000000000,2000000000,500000000,750000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRLLL,validSlab3RRLLR⟩

def treeSlab3RRL : Tree := .branch .a treeSlab3RRLL treeSlab3RRLR
theorem validSlab3RRL : check treeSlab3RRL ⟨1000000000,2000000000,500000000,750000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRLL,validSlab3RRLR⟩

def treeSlab3RRRLLL : Tree := .branch .h treeSlab3RRRLLLL treeSlab3RRRLLLR
theorem validSlab3RRRLLL : check treeSlab3RRRLLL ⟨1000000000,1500000000,750000000,1000000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRRLLLL,validSlab3RRRLLLR⟩

def treeSlab3RRRLL : Tree := .branch .b treeSlab3RRRLLL treeSlab3RRRLLR
theorem validSlab3RRRLL : check treeSlab3RRRLL ⟨1000000000,2000000000,750000000,1000000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRRLLL,validSlab3RRRLLR⟩

def treeSlab3RRRLRL : Tree := .branch .h treeSlab3RRRLRLL treeSlab3RRRLRLR
theorem validSlab3RRRLRL : check treeSlab3RRRLRL ⟨1000000000,1500000000,750000000,1000000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRRLRLL,validSlab3RRRLRLR⟩

def treeSlab3RRRLR : Tree := .branch .b treeSlab3RRRLRL treeSlab3RRRLRR
theorem validSlab3RRRLR : check treeSlab3RRRLR ⟨1000000000,2000000000,750000000,1000000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRRLRL,validSlab3RRRLRR⟩

def treeSlab3RRRL : Tree := .branch .j treeSlab3RRRLL treeSlab3RRRLR
theorem validSlab3RRRL : check treeSlab3RRRL ⟨1000000000,2000000000,750000000,1000000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRRLL,validSlab3RRRLR⟩

def treeSlab3RRR : Tree := .branch .a treeSlab3RRRL treeSlab3RRRR
theorem validSlab3RRR : check treeSlab3RRR ⟨1000000000,2000000000,750000000,1000000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRRL,validSlab3RRRR⟩

def treeSlab3RR : Tree := .branch .h treeSlab3RRL treeSlab3RRR
theorem validSlab3RR : check treeSlab3RR ⟨1000000000,2000000000,500000000,1000000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RRL,validSlab3RRR⟩

def treeSlab3R : Tree := .branch .a treeSlab3RL treeSlab3RR
theorem validSlab3R : check treeSlab3R ⟨1000000000,2000000000,500000000,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RL,validSlab3RR⟩

def treeSlab3 : Tree := .branch .h treeSlab3L treeSlab3R
theorem validSlab3 : check treeSlab3 ⟨1000000000,2000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3L,validSlab3R⟩

def treeSlab4LLLLLLRRL : Tree := .branch .h treeSlab4LLLLLLRRLL treeSlab4LLLLLLRRLR
theorem validSlab4LLLLLLRRL : check treeSlab4LLLLLLRRL ⟨2000000000,2500000000,0,125000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLRRLL,validSlab4LLLLLLRRLR⟩

def treeSlab4LLLLLLRRRLR : Tree := .branch .j treeSlab4LLLLLLRRRLRL treeSlab4LLLLLLRRRLRR
theorem validSlab4LLLLLLRRRLR : check treeSlab4LLLLLLRRRLR ⟨2500000000,3000000000,0,62500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLRRRLRL,validSlab4LLLLLLRRRLRR⟩

def treeSlab4LLLLLLRRRL : Tree := .branch .a treeSlab4LLLLLLRRRLL treeSlab4LLLLLLRRRLR
theorem validSlab4LLLLLLRRRL : check treeSlab4LLLLLLRRRL ⟨2500000000,3000000000,0,62500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLRRRLL,validSlab4LLLLLLRRRLR⟩

def treeSlab4LLLLLLRRR : Tree := .branch .h treeSlab4LLLLLLRRRL treeSlab4LLLLLLRRRR
theorem validSlab4LLLLLLRRR : check treeSlab4LLLLLLRRR ⟨2500000000,3000000000,0,125000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLRRRL,validSlab4LLLLLLRRRR⟩

def treeSlab4LLLLLLRR : Tree := .branch .b treeSlab4LLLLLLRRL treeSlab4LLLLLLRRR
theorem validSlab4LLLLLLRR : check treeSlab4LLLLLLRR ⟨2000000000,3000000000,0,125000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLRRL,validSlab4LLLLLLRRR⟩

def treeSlab4LLLLLLR : Tree := .branch .j treeSlab4LLLLLLRL treeSlab4LLLLLLRR
theorem validSlab4LLLLLLR : check treeSlab4LLLLLLR ⟨2000000000,3000000000,0,125000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLRL,validSlab4LLLLLLRR⟩

def treeSlab4LLLLLL : Tree := .branch .a treeSlab4LLLLLLL treeSlab4LLLLLLR
theorem validSlab4LLLLLL : check treeSlab4LLLLLL ⟨2000000000,3000000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLLL,validSlab4LLLLLLR⟩

def treeSlab4LLLLLRR : Tree := .branch .j treeSlab4LLLLLRRL treeSlab4LLLLLRRR
theorem validSlab4LLLLLRR : check treeSlab4LLLLLRR ⟨2000000000,3000000000,125000000,250000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLRRL,validSlab4LLLLLRRR⟩

def treeSlab4LLLLLR : Tree := .branch .a treeSlab4LLLLLRL treeSlab4LLLLLRR
theorem validSlab4LLLLLR : check treeSlab4LLLLLR ⟨2000000000,3000000000,125000000,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLRL,validSlab4LLLLLRR⟩

def treeSlab4LLLLL : Tree := .branch .h treeSlab4LLLLLL treeSlab4LLLLLR
theorem validSlab4LLLLL : check treeSlab4LLLLL ⟨2000000000,3000000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLL,validSlab4LLLLLR⟩

def treeSlab4LLLLRL : Tree := .branch .a treeSlab4LLLLRLL treeSlab4LLLLRLR
theorem validSlab4LLLLRL : check treeSlab4LLLLRL ⟨3000000000,4000000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLRLL,validSlab4LLLLRLR⟩

def treeSlab4LLLLR : Tree := .branch .h treeSlab4LLLLRL treeSlab4LLLLRR
theorem validSlab4LLLLR : check treeSlab4LLLLR ⟨3000000000,4000000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLRL,validSlab4LLLLRR⟩

def treeSlab4LLLL : Tree := .branch .b treeSlab4LLLLL treeSlab4LLLLR
theorem validSlab4LLLL : check treeSlab4LLLL ⟨2000000000,4000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLL,validSlab4LLLLR⟩

def treeSlab4LLLRLLLLRRLLRL : Tree := .branch .h treeSlab4LLLRLLLLRRLLRLL treeSlab4LLLRLLLLRRLLRLR
theorem validSlab4LLLRLLLLRRLLRL : check treeSlab4LLLRLLLLRRLLRL ⟨2500000000,2750000000,0,62500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLRRLLRLL,validSlab4LLLRLLLLRRLLRLR⟩

def treeSlab4LLLRLLLLRRLLR : Tree := .branch .b treeSlab4LLLRLLLLRRLLRL treeSlab4LLLRLLLLRRLLRR
theorem validSlab4LLLRLLLLRRLLR : check treeSlab4LLLRLLLLRRLLR ⟨2500000000,3000000000,0,62500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLRRLLRL,validSlab4LLLRLLLLRRLLRR⟩

def treeSlab4LLLRLLLLRRLL : Tree := .branch .j treeSlab4LLLRLLLLRRLLL treeSlab4LLLRLLLLRRLLR
theorem validSlab4LLLRLLLLRRLL : check treeSlab4LLLRLLLLRRLL ⟨2500000000,3000000000,0,62500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLRRLLL,validSlab4LLLRLLLLRRLLR⟩

def treeSlab4LLLRLLLLRRL : Tree := .branch .a treeSlab4LLLRLLLLRRLL treeSlab4LLLRLLLLRRLR
theorem validSlab4LLLRLLLLRRL : check treeSlab4LLLRLLLLRRL ⟨2500000000,3000000000,0,62500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLRRLL,validSlab4LLLRLLLLRRLR⟩

def treeSlab4LLLRLLLLRR : Tree := .branch .h treeSlab4LLLRLLLLRRL treeSlab4LLLRLLLLRRR
theorem validSlab4LLLRLLLLRR : check treeSlab4LLLRLLLLRR ⟨2500000000,3000000000,0,125000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLRRL,validSlab4LLLRLLLLRRR⟩

def treeSlab4LLLRLLLLR : Tree := .branch .b treeSlab4LLLRLLLLRL treeSlab4LLLRLLLLRR
theorem validSlab4LLLRLLLLR : check treeSlab4LLLRLLLLR ⟨2000000000,3000000000,0,125000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLRL,validSlab4LLLRLLLLRR⟩

def treeSlab4LLLRLLLL : Tree := .branch .j treeSlab4LLLRLLLLL treeSlab4LLLRLLLLR
theorem validSlab4LLLRLLLL : check treeSlab4LLLRLLLL ⟨2000000000,3000000000,0,125000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLLL,validSlab4LLLRLLLLR⟩

def treeSlab4LLLRLLL : Tree := .branch .a treeSlab4LLLRLLLL treeSlab4LLLRLLLR
theorem validSlab4LLLRLLL : check treeSlab4LLLRLLL ⟨2000000000,3000000000,0,125000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLLL,validSlab4LLLRLLLR⟩

def treeSlab4LLLRLLRLRL : Tree := .branch .h treeSlab4LLLRLLRLRLL treeSlab4LLLRLLRLRLR
theorem validSlab4LLLRLLRLRL : check treeSlab4LLLRLLRLRL ⟨2000000000,2500000000,125000000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLRLRLL,validSlab4LLLRLLRLRLR⟩

def treeSlab4LLLRLLRLR : Tree := .branch .b treeSlab4LLLRLLRLRL treeSlab4LLLRLLRLRR
theorem validSlab4LLLRLLRLR : check treeSlab4LLLRLLRLR ⟨2000000000,3000000000,125000000,250000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLRLRL,validSlab4LLLRLLRLRR⟩

def treeSlab4LLLRLLRL : Tree := .branch .j treeSlab4LLLRLLRLL treeSlab4LLLRLLRLR
theorem validSlab4LLLRLLRL : check treeSlab4LLLRLLRL ⟨2000000000,3000000000,125000000,250000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLRLL,validSlab4LLLRLLRLR⟩

def treeSlab4LLLRLLR : Tree := .branch .a treeSlab4LLLRLLRL treeSlab4LLLRLLRR
theorem validSlab4LLLRLLR : check treeSlab4LLLRLLR ⟨2000000000,3000000000,125000000,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLRL,validSlab4LLLRLLRR⟩

def treeSlab4LLLRLL : Tree := .branch .h treeSlab4LLLRLLL treeSlab4LLLRLLR
theorem validSlab4LLLRLL : check treeSlab4LLLRLL ⟨2000000000,3000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLL,validSlab4LLLRLLR⟩

def treeSlab4LLLRLRL : Tree := .branch .a treeSlab4LLLRLRLL treeSlab4LLLRLRLR
theorem validSlab4LLLRLRL : check treeSlab4LLLRLRL ⟨3000000000,4000000000,0,125000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLRLL,validSlab4LLLRLRLR⟩

def treeSlab4LLLRLR : Tree := .branch .h treeSlab4LLLRLRL treeSlab4LLLRLRR
theorem validSlab4LLLRLR : check treeSlab4LLLRLR ⟨3000000000,4000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLRL,validSlab4LLLRLRR⟩

def treeSlab4LLLRL : Tree := .branch .b treeSlab4LLLRLL treeSlab4LLLRLR
theorem validSlab4LLLRL : check treeSlab4LLLRL ⟨2000000000,4000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLL,validSlab4LLLRLR⟩

def treeSlab4LLLRRLLLRLLLL : Tree := .branch .a treeSlab4LLLRRLLLRLLLLL treeSlab4LLLRRLLLRLLLLR
theorem validSlab4LLLRRLLLRLLLL : check treeSlab4LLLRRLLLRLLLL ⟨2500000000,2750000000,0,31250000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLLLL,validSlab4LLLRRLLLRLLLLR⟩

def treeSlab4LLLRRLLLRLLL : Tree := .branch .h treeSlab4LLLRRLLLRLLLL treeSlab4LLLRRLLLRLLLR
theorem validSlab4LLLRRLLLRLLL : check treeSlab4LLLRRLLLRLLL ⟨2500000000,2750000000,0,62500000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLLL,validSlab4LLLRRLLLRLLLR⟩

def treeSlab4LLLRRLLLRLLRLRRLL : Tree := .branch .a treeSlab4LLLRRLLLRLLRLRRLLL treeSlab4LLLRRLLLRLLRLRRLLR
theorem validSlab4LLLRRLLLRLLRLRRLL : check treeSlab4LLLRRLLLRLLRLRRLL ⟨2750000000,2875000000,0,15625000,281250000,312500000,281250000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLRLRRLLL,validSlab4LLLRRLLLRLLRLRRLLR⟩

def treeSlab4LLLRRLLLRLLRLRRL : Tree := .branch .h treeSlab4LLLRRLLLRLLRLRRLL treeSlab4LLLRRLLLRLLRLRRLR
theorem validSlab4LLLRRLLLRLLRLRRL : check treeSlab4LLLRRLLLRLLRLRRL ⟨2750000000,2875000000,0,31250000,281250000,312500000,281250000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLRLRRLL,validSlab4LLLRRLLLRLLRLRRLR⟩

def treeSlab4LLLRRLLLRLLRLRR : Tree := .branch .b treeSlab4LLLRRLLLRLLRLRRL treeSlab4LLLRRLLLRLLRLRRR
theorem validSlab4LLLRRLLLRLLRLRR : check treeSlab4LLLRRLLLRLLRLRR ⟨2750000000,3000000000,0,31250000,281250000,312500000,281250000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLRLRRL,validSlab4LLLRRLLLRLLRLRRR⟩

def treeSlab4LLLRRLLLRLLRLR : Tree := .branch .j treeSlab4LLLRRLLLRLLRLRL treeSlab4LLLRRLLLRLLRLRR
theorem validSlab4LLLRRLLLRLLRLR : check treeSlab4LLLRRLLLRLLRLR ⟨2750000000,3000000000,0,31250000,281250000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLRLRL,validSlab4LLLRRLLLRLLRLRR⟩

def treeSlab4LLLRRLLLRLLRL : Tree := .branch .a treeSlab4LLLRRLLLRLLRLL treeSlab4LLLRRLLLRLLRLR
theorem validSlab4LLLRRLLLRLLRL : check treeSlab4LLLRRLLLRLLRL ⟨2750000000,3000000000,0,31250000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLRLL,validSlab4LLLRRLLLRLLRLR⟩

def treeSlab4LLLRRLLLRLLR : Tree := .branch .h treeSlab4LLLRRLLLRLLRL treeSlab4LLLRRLLLRLLRR
theorem validSlab4LLLRRLLLRLLR : check treeSlab4LLLRRLLLRLLR ⟨2750000000,3000000000,0,62500000,250000000,312500000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLRL,validSlab4LLLRRLLLRLLRR⟩

def treeSlab4LLLRRLLLRLL : Tree := .branch .b treeSlab4LLLRRLLLRLLL treeSlab4LLLRRLLLRLLR
theorem validSlab4LLLRRLLLRLL : check treeSlab4LLLRRLLLRLL ⟨2500000000,3000000000,0,62500000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLLL,validSlab4LLLRRLLLRLLR⟩

def treeSlab4LLLRRLLLRLRLRLLR : Tree := .branch .b treeSlab4LLLRRLLLRLRLRLLRL treeSlab4LLLRRLLLRLRLRLLRR
theorem validSlab4LLLRRLLLRLRLRLLR : check treeSlab4LLLRRLLLRLRLRLLR ⟨2750000000,3000000000,0,31250000,312500000,343750000,281250000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRLRLLRL,validSlab4LLLRRLLLRLRLRLLRR⟩

def treeSlab4LLLRRLLLRLRLRLL : Tree := .branch .j treeSlab4LLLRRLLLRLRLRLLL treeSlab4LLLRRLLLRLRLRLLR
theorem validSlab4LLLRRLLLRLRLRLL : check treeSlab4LLLRRLLLRLRLRLL ⟨2750000000,3000000000,0,31250000,312500000,343750000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRLRLLL,validSlab4LLLRRLLLRLRLRLLR⟩

def treeSlab4LLLRRLLLRLRLRL : Tree := .branch .a treeSlab4LLLRRLLLRLRLRLL treeSlab4LLLRRLLLRLRLRLR
theorem validSlab4LLLRRLLLRLRLRL : check treeSlab4LLLRRLLLRLRLRL ⟨2750000000,3000000000,0,31250000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRLRLL,validSlab4LLLRRLLLRLRLRLR⟩

def treeSlab4LLLRRLLLRLRLR : Tree := .branch .h treeSlab4LLLRRLLLRLRLRL treeSlab4LLLRRLLLRLRLRR
theorem validSlab4LLLRRLLLRLRLR : check treeSlab4LLLRRLLLRLRLR ⟨2750000000,3000000000,0,62500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRLRL,validSlab4LLLRRLLLRLRLRR⟩

def treeSlab4LLLRRLLLRLRL : Tree := .branch .b treeSlab4LLLRRLLLRLRLL treeSlab4LLLRRLLLRLRLR
theorem validSlab4LLLRRLLLRLRL : check treeSlab4LLLRRLLLRLRL ⟨2500000000,3000000000,0,62500000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRLL,validSlab4LLLRRLLLRLRLR⟩

def treeSlab4LLLRRLLLRLRRRLLRLL : Tree := .branch .b treeSlab4LLLRRLLLRLRRRLLRLLL treeSlab4LLLRRLLLRLRRRLLRLLR
theorem validSlab4LLLRRLLLRLRRRLLRLL : check treeSlab4LLLRRLLLRLRRRLLRLL ⟨2875000000,3000000000,0,15625000,312500000,328125000,312500000,343750000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRLLRLLL,validSlab4LLLRRLLLRLRRRLLRLLR⟩

def treeSlab4LLLRRLLLRLRRRLLRLR : Tree := .branch .j treeSlab4LLLRRLLLRLRRRLLRLRL treeSlab4LLLRRLLLRLRRRLLRLRR
theorem validSlab4LLLRRLLLRLRRRLLRLR : check treeSlab4LLLRRLLLRLRRRLLRLR ⟨2875000000,3000000000,0,15625000,328125000,343750000,312500000,343750000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRLLRLRL,validSlab4LLLRRLLLRLRRRLLRLRR⟩

def treeSlab4LLLRRLLLRLRRRLLRL : Tree := .branch .a treeSlab4LLLRRLLLRLRRRLLRLL treeSlab4LLLRRLLLRLRRRLLRLR
theorem validSlab4LLLRRLLLRLRRRLLRL : check treeSlab4LLLRRLLLRLRRRLLRL ⟨2875000000,3000000000,0,15625000,312500000,343750000,312500000,343750000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRLLRLL,validSlab4LLLRRLLLRLRRRLLRLR⟩

def treeSlab4LLLRRLLLRLRRRLLR : Tree := .branch .h treeSlab4LLLRRLLLRLRRRLLRL treeSlab4LLLRRLLLRLRRRLLRR
theorem validSlab4LLLRRLLLRLRRRLLR : check treeSlab4LLLRRLLLRLRRRLLR ⟨2875000000,3000000000,0,31250000,312500000,343750000,312500000,343750000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRLLRL,validSlab4LLLRRLLLRLRRRLLRR⟩

def treeSlab4LLLRRLLLRLRRRLL : Tree := .branch .b treeSlab4LLLRRLLLRLRRRLLL treeSlab4LLLRRLLLRLRRRLLR
theorem validSlab4LLLRRLLLRLRRRLL : check treeSlab4LLLRRLLLRLRRRLL ⟨2750000000,3000000000,0,31250000,312500000,343750000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRLLL,validSlab4LLLRRLLLRLRRRLLR⟩

def treeSlab4LLLRRLLLRLRRRL : Tree := .branch .a treeSlab4LLLRRLLLRLRRRLL treeSlab4LLLRRLLLRLRRRLR
theorem validSlab4LLLRRLLLRLRRRL : check treeSlab4LLLRRLLLRLRRRL ⟨2750000000,3000000000,0,31250000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRLL,validSlab4LLLRRLLLRLRRRLR⟩

def treeSlab4LLLRRLLLRLRRRR : Tree := .branch .a treeSlab4LLLRRLLLRLRRRRL treeSlab4LLLRRLLLRLRRRRR
theorem validSlab4LLLRRLLLRLRRRR : check treeSlab4LLLRRLLLRLRRRR ⟨2750000000,3000000000,31250000,62500000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRRL,validSlab4LLLRRLLLRLRRRRR⟩

def treeSlab4LLLRRLLLRLRRR : Tree := .branch .h treeSlab4LLLRRLLLRLRRRL treeSlab4LLLRRLLLRLRRRR
theorem validSlab4LLLRRLLLRLRRR : check treeSlab4LLLRRLLLRLRRR ⟨2750000000,3000000000,0,62500000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRRL,validSlab4LLLRRLLLRLRRRR⟩

def treeSlab4LLLRRLLLRLRR : Tree := .branch .b treeSlab4LLLRRLLLRLRRL treeSlab4LLLRRLLLRLRRR
theorem validSlab4LLLRRLLLRLRR : check treeSlab4LLLRRLLLRLRR ⟨2500000000,3000000000,0,62500000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRRL,validSlab4LLLRRLLLRLRRR⟩

def treeSlab4LLLRRLLLRLR : Tree := .branch .j treeSlab4LLLRRLLLRLRL treeSlab4LLLRRLLLRLRR
theorem validSlab4LLLRRLLLRLR : check treeSlab4LLLRRLLLRLR ⟨2500000000,3000000000,0,62500000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLRL,validSlab4LLLRRLLLRLRR⟩

def treeSlab4LLLRRLLLRL : Tree := .branch .a treeSlab4LLLRRLLLRLL treeSlab4LLLRRLLLRLR
theorem validSlab4LLLRRLLLRL : check treeSlab4LLLRRLLLRL ⟨2500000000,3000000000,0,62500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRLL,validSlab4LLLRRLLLRLR⟩

def treeSlab4LLLRRLLLRRL : Tree := .branch .b treeSlab4LLLRRLLLRRLL treeSlab4LLLRRLLLRRLR
theorem validSlab4LLLRRLLLRRL : check treeSlab4LLLRRLLLRRL ⟨2500000000,3000000000,62500000,125000000,250000000,312500000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRRLL,validSlab4LLLRRLLLRRLR⟩

def treeSlab4LLLRRLLLRRRL : Tree := .branch .b treeSlab4LLLRRLLLRRRLL treeSlab4LLLRRLLLRRRLR
theorem validSlab4LLLRRLLLRRRL : check treeSlab4LLLRRLLLRRRL ⟨2500000000,3000000000,62500000,125000000,312500000,375000000,250000000,312500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRRRLL,validSlab4LLLRRLLLRRRLR⟩

def treeSlab4LLLRRLLLRRR : Tree := .branch .j treeSlab4LLLRRLLLRRRL treeSlab4LLLRRLLLRRRR
theorem validSlab4LLLRRLLLRRR : check treeSlab4LLLRRLLLRRR ⟨2500000000,3000000000,62500000,125000000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRRRL,validSlab4LLLRRLLLRRRR⟩

def treeSlab4LLLRRLLLRR : Tree := .branch .a treeSlab4LLLRRLLLRRL treeSlab4LLLRRLLLRRR
theorem validSlab4LLLRRLLLRR : check treeSlab4LLLRRLLLRR ⟨2500000000,3000000000,62500000,125000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRRL,validSlab4LLLRRLLLRRR⟩

def treeSlab4LLLRRLLLR : Tree := .branch .h treeSlab4LLLRRLLLRL treeSlab4LLLRRLLLRR
theorem validSlab4LLLRRLLLR : check treeSlab4LLLRRLLLR ⟨2500000000,3000000000,0,125000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLRL,validSlab4LLLRRLLLRR⟩

def treeSlab4LLLRRLLL : Tree := .branch .b treeSlab4LLLRRLLLL treeSlab4LLLRRLLLR
theorem validSlab4LLLRRLLL : check treeSlab4LLLRRLLL ⟨2000000000,3000000000,0,125000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLLL,validSlab4LLLRRLLLR⟩

def treeSlab4LLLRRLLRLR : Tree := .branch .h treeSlab4LLLRRLLRLRL treeSlab4LLLRRLLRLRR
theorem validSlab4LLLRRLLRLR : check treeSlab4LLLRRLLRLR ⟨2500000000,3000000000,0,125000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLRLRL,validSlab4LLLRRLLRLRR⟩

def treeSlab4LLLRRLLRL : Tree := .branch .b treeSlab4LLLRRLLRLL treeSlab4LLLRRLLRLR
theorem validSlab4LLLRRLLRL : check treeSlab4LLLRRLLRL ⟨2000000000,3000000000,0,125000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLRLL,validSlab4LLLRRLLRLR⟩

def treeSlab4LLLRRLLR : Tree := .branch .j treeSlab4LLLRRLLRL treeSlab4LLLRRLLRR
theorem validSlab4LLLRRLLR : check treeSlab4LLLRRLLR ⟨2000000000,3000000000,0,125000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLRL,validSlab4LLLRRLLRR⟩

def treeSlab4LLLRRLL : Tree := .branch .a treeSlab4LLLRRLLL treeSlab4LLLRRLLR
theorem validSlab4LLLRRLL : check treeSlab4LLLRRLL ⟨2000000000,3000000000,0,125000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLLL,validSlab4LLLRRLLR⟩

def treeSlab4LLLRRLRLRL : Tree := .branch .a treeSlab4LLLRRLRLRLL treeSlab4LLLRRLRLRLR
theorem validSlab4LLLRRLRLRL : check treeSlab4LLLRRLRLRL ⟨2500000000,3000000000,125000000,187500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLRLRLL,validSlab4LLLRRLRLRLR⟩

def treeSlab4LLLRRLRLR : Tree := .branch .h treeSlab4LLLRRLRLRL treeSlab4LLLRRLRLRR
theorem validSlab4LLLRRLRLR : check treeSlab4LLLRRLRLR ⟨2500000000,3000000000,125000000,250000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLRLRL,validSlab4LLLRRLRLRR⟩

def treeSlab4LLLRRLRL : Tree := .branch .b treeSlab4LLLRRLRLL treeSlab4LLLRRLRLR
theorem validSlab4LLLRRLRL : check treeSlab4LLLRRLRL ⟨2000000000,3000000000,125000000,250000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLRLL,validSlab4LLLRRLRLR⟩

def treeSlab4LLLRRLR : Tree := .branch .a treeSlab4LLLRRLRL treeSlab4LLLRRLRR
theorem validSlab4LLLRRLR : check treeSlab4LLLRRLR ⟨2000000000,3000000000,125000000,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLRL,validSlab4LLLRRLRR⟩

def treeSlab4LLLRRL : Tree := .branch .h treeSlab4LLLRRLL treeSlab4LLLRRLR
theorem validSlab4LLLRRL : check treeSlab4LLLRRL ⟨2000000000,3000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLL,validSlab4LLLRRLR⟩

def treeSlab4LLLRRRLLLLRRLL : Tree := .branch .a treeSlab4LLLRRRLLLLRRLLL treeSlab4LLLRRRLLLLRRLLR
theorem validSlab4LLLRRRLLLLRRLL : check treeSlab4LLLRRRLLLLRRLL ⟨3000000000,3250000000,0,31250000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLLLRRLLL,validSlab4LLLRRRLLLLRRLLR⟩

def treeSlab4LLLRRRLLLLRRL : Tree := .branch .h treeSlab4LLLRRRLLLLRRLL treeSlab4LLLRRRLLLLRRLR
theorem validSlab4LLLRRRLLLLRRL : check treeSlab4LLLRRRLLLLRRL ⟨3000000000,3250000000,0,62500000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLLLRRLL,validSlab4LLLRRRLLLLRRLR⟩

def treeSlab4LLLRRRLLLLRR : Tree := .branch .b treeSlab4LLLRRRLLLLRRL treeSlab4LLLRRRLLLLRRR
theorem validSlab4LLLRRRLLLLRR : check treeSlab4LLLRRRLLLLRR ⟨3000000000,3500000000,0,62500000,312500000,375000000,312500000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLLLRRL,validSlab4LLLRRRLLLLRRR⟩

def treeSlab4LLLRRRLLLLR : Tree := .branch .j treeSlab4LLLRRRLLLLRL treeSlab4LLLRRRLLLLRR
theorem validSlab4LLLRRRLLLLR : check treeSlab4LLLRRRLLLLR ⟨3000000000,3500000000,0,62500000,312500000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLLLRL,validSlab4LLLRRRLLLLRR⟩

def treeSlab4LLLRRRLLLL : Tree := .branch .a treeSlab4LLLRRRLLLLL treeSlab4LLLRRRLLLLR
theorem validSlab4LLLRRRLLLL : check treeSlab4LLLRRRLLLL ⟨3000000000,3500000000,0,62500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLLLL,validSlab4LLLRRRLLLLR⟩

def treeSlab4LLLRRRLLL : Tree := .branch .h treeSlab4LLLRRRLLLL treeSlab4LLLRRRLLLR
theorem validSlab4LLLRRRLLL : check treeSlab4LLLRRRLLL ⟨3000000000,3500000000,0,125000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLLL,validSlab4LLLRRRLLLR⟩

def treeSlab4LLLRRRLL : Tree := .branch .b treeSlab4LLLRRRLLL treeSlab4LLLRRRLLR
theorem validSlab4LLLRRRLL : check treeSlab4LLLRRRLL ⟨3000000000,4000000000,0,125000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLLL,validSlab4LLLRRRLLR⟩

def treeSlab4LLLRRRL : Tree := .branch .a treeSlab4LLLRRRLL treeSlab4LLLRRRLR
theorem validSlab4LLLRRRL : check treeSlab4LLLRRRL ⟨3000000000,4000000000,0,125000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRLL,validSlab4LLLRRRLR⟩

def treeSlab4LLLRRR : Tree := .branch .h treeSlab4LLLRRRL treeSlab4LLLRRRR
theorem validSlab4LLLRRR : check treeSlab4LLLRRR ⟨3000000000,4000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRRL,validSlab4LLLRRRR⟩

def treeSlab4LLLRR : Tree := .branch .b treeSlab4LLLRRL treeSlab4LLLRRR
theorem validSlab4LLLRR : check treeSlab4LLLRR ⟨2000000000,4000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRL,validSlab4LLLRRR⟩

def treeSlab4LLLR : Tree := .branch .j treeSlab4LLLRL treeSlab4LLLRR
theorem validSlab4LLLR : check treeSlab4LLLR ⟨2000000000,4000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRL,validSlab4LLLRR⟩

def treeSlab4LLL : Tree := .branch .a treeSlab4LLLL treeSlab4LLLR
theorem validSlab4LLL : check treeSlab4LLL ⟨2000000000,4000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLL,validSlab4LLLR⟩

def treeSlab4LLRL : Tree := .branch .b treeSlab4LLRLL treeSlab4LLRLR
theorem validSlab4LLRL : check treeSlab4LLRL ⟨2000000000,4000000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRLL,validSlab4LLRLR⟩

def treeSlab4LLRRLLL : Tree := .branch .a treeSlab4LLRRLLLL treeSlab4LLRRLLLR
theorem validSlab4LLRRLLL : check treeSlab4LLRRLLL ⟨2000000000,3000000000,250000000,375000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRLLLL,validSlab4LLRRLLLR⟩

def treeSlab4LLRRLL : Tree := .branch .h treeSlab4LLRRLLL treeSlab4LLRRLLR
theorem validSlab4LLRRLL : check treeSlab4LLRRLL ⟨2000000000,3000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRLLL,validSlab4LLRRLLR⟩

def treeSlab4LLRRL : Tree := .branch .b treeSlab4LLRRLL treeSlab4LLRRLR
theorem validSlab4LLRRL : check treeSlab4LLRRL ⟨2000000000,4000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRLL,validSlab4LLRRLR⟩

def treeSlab4LLRRRLLL : Tree := .branch .b treeSlab4LLRRRLLLL treeSlab4LLRRRLLLR
theorem validSlab4LLRRRLLL : check treeSlab4LLRRRLLL ⟨2000000000,3000000000,250000000,375000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRRLLLL,validSlab4LLRRRLLLR⟩

def treeSlab4LLRRRLL : Tree := .branch .a treeSlab4LLRRRLLL treeSlab4LLRRRLLR
theorem validSlab4LLRRRLL : check treeSlab4LLRRRLL ⟨2000000000,3000000000,250000000,375000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRRLLL,validSlab4LLRRRLLR⟩

def treeSlab4LLRRRL : Tree := .branch .h treeSlab4LLRRRLL treeSlab4LLRRRLR
theorem validSlab4LLRRRL : check treeSlab4LLRRRL ⟨2000000000,3000000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRRLL,validSlab4LLRRRLR⟩

def treeSlab4LLRRR : Tree := .branch .b treeSlab4LLRRRL treeSlab4LLRRRR
theorem validSlab4LLRRR : check treeSlab4LLRRR ⟨2000000000,4000000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRRL,validSlab4LLRRRR⟩

def treeSlab4LLRR : Tree := .branch .j treeSlab4LLRRL treeSlab4LLRRR
theorem validSlab4LLRR : check treeSlab4LLRR ⟨2000000000,4000000000,250000000,500000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRL,validSlab4LLRRR⟩

def treeSlab4LLR : Tree := .branch .a treeSlab4LLRL treeSlab4LLRR
theorem validSlab4LLR : check treeSlab4LLR ⟨2000000000,4000000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRL,validSlab4LLRR⟩

def treeSlab4LL : Tree := .branch .h treeSlab4LLL treeSlab4LLR
theorem validSlab4LL : check treeSlab4LL ⟨2000000000,4000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLL,validSlab4LLR⟩

def treeSlab4LRR : Tree := .branch .a treeSlab4LRRL treeSlab4LRRR
theorem validSlab4LRR : check treeSlab4LRR ⟨2000000000,4000000000,250000000,500000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LRRL,validSlab4LRRR⟩

def treeSlab4LR : Tree := .branch .h treeSlab4LRL treeSlab4LRR
theorem validSlab4LR : check treeSlab4LR ⟨2000000000,4000000000,0,500000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LRL,validSlab4LRR⟩

def treeSlab4L : Tree := .branch .a treeSlab4LL treeSlab4LR
theorem validSlab4L : check treeSlab4L ⟨2000000000,4000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LL,validSlab4LR⟩

def treeSlab4RLLR : Tree := .branch .j treeSlab4RLLRL treeSlab4RLLRR
theorem validSlab4RLLR : check treeSlab4RLLR ⟨2000000000,4000000000,500000000,750000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RLLRL,validSlab4RLLRR⟩

def treeSlab4RLL : Tree := .branch .a treeSlab4RLLL treeSlab4RLLR
theorem validSlab4RLL : check treeSlab4RLL ⟨2000000000,4000000000,500000000,750000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RLLL,validSlab4RLLR⟩

def treeSlab4RL : Tree := .branch .h treeSlab4RLL treeSlab4RLR
theorem validSlab4RL : check treeSlab4RL ⟨2000000000,4000000000,500000000,1000000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RLL,validSlab4RLR⟩

def treeSlab4R : Tree := .branch .a treeSlab4RL treeSlab4RR
theorem validSlab4R : check treeSlab4R ⟨2000000000,4000000000,500000000,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RL,validSlab4RR⟩

def treeSlab4 : Tree := .branch .h treeSlab4L treeSlab4R
theorem validSlab4 : check treeSlab4 ⟨2000000000,4000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4L,validSlab4R⟩

def treeSlab5LLLLL : Tree := .branch .h treeSlab5LLLLLL treeSlab5LLLLLR
theorem validSlab5LLLLL : check treeSlab5LLLLL ⟨4000000000,6000000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLLLLL,validSlab5LLLLLR⟩

def treeSlab5LLLL : Tree := .branch .b treeSlab5LLLLL treeSlab5LLLLR
theorem validSlab5LLLL : check treeSlab5LLLL ⟨4000000000,8000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLLLL,validSlab5LLLLR⟩

def treeSlab5LLLR : Tree := .branch .j treeSlab5LLLRL treeSlab5LLLRR
theorem validSlab5LLLR : check treeSlab5LLLR ⟨4000000000,8000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLLRL,validSlab5LLLRR⟩

def treeSlab5LLL : Tree := .branch .a treeSlab5LLLL treeSlab5LLLR
theorem validSlab5LLL : check treeSlab5LLL ⟨4000000000,8000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLLL,validSlab5LLLR⟩

def treeSlab5LLR : Tree := .branch .a treeSlab5LLRL treeSlab5LLRR
theorem validSlab5LLR : check treeSlab5LLR ⟨4000000000,8000000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLRL,validSlab5LLRR⟩

def treeSlab5LL : Tree := .branch .h treeSlab5LLL treeSlab5LLR
theorem validSlab5LL : check treeSlab5LL ⟨4000000000,8000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLL,validSlab5LLR⟩

def treeSlab5L : Tree := .branch .a treeSlab5LL treeSlab5LR
theorem validSlab5L : check treeSlab5L ⟨4000000000,8000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LL,validSlab5LR⟩

def treeSlab5 : Tree := .branch .h treeSlab5L treeSlab5R
theorem validSlab5 : check treeSlab5 ⟨4000000000,8000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5L,validSlab5R⟩

def treeSlab6LLLL : Tree := .branch .h treeSlab6LLLLL treeSlab6LLLLR
theorem validSlab6LLLL : check treeSlab6LLLL ⟨8000000000,12000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab6LLLLL,validSlab6LLLLR⟩

def treeSlab6LLL : Tree := .branch .a treeSlab6LLLL treeSlab6LLLR
theorem validSlab6LLL : check treeSlab6LLL ⟨8000000000,12000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab6LLLL,validSlab6LLLR⟩

def treeSlab6LL : Tree := .branch .h treeSlab6LLL treeSlab6LLR
theorem validSlab6LL : check treeSlab6LL ⟨8000000000,12000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab6LLL,validSlab6LLR⟩

def treeSlab6L : Tree := .branch .a treeSlab6LL treeSlab6LR
theorem validSlab6L : check treeSlab6L ⟨8000000000,12000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab6LL,validSlab6LR⟩

def treeSlab6 : Tree := .branch .h treeSlab6L treeSlab6R
theorem validSlab6 : check treeSlab6 ⟨8000000000,12000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab6L,validSlab6R⟩

def treeSlab7LLLL : Tree := .branch .h treeSlab7LLLLL treeSlab7LLLLR
theorem validSlab7LLLL : check treeSlab7LLLL ⟨12000000000,16000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab7LLLLL,validSlab7LLLLR⟩

def treeSlab7LLL : Tree := .branch .a treeSlab7LLLL treeSlab7LLLR
theorem validSlab7LLL : check treeSlab7LLL ⟨12000000000,16000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab7LLLL,validSlab7LLLR⟩

def treeSlab7LL : Tree := .branch .h treeSlab7LLL treeSlab7LLR
theorem validSlab7LL : check treeSlab7LL ⟨12000000000,16000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab7LLL,validSlab7LLR⟩

def treeSlab7L : Tree := .branch .a treeSlab7LL treeSlab7LR
theorem validSlab7L : check treeSlab7L ⟨12000000000,16000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab7LL,validSlab7LR⟩

def treeSlab7 : Tree := .branch .h treeSlab7L treeSlab7R
theorem validSlab7 : check treeSlab7 ⟨12000000000,16000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab7L,validSlab7R⟩

def treeSlab8LLLLLLR : Tree := .branch .h treeSlab8LLLLLLRL treeSlab8LLLLLLRR
theorem validSlab8LLLLLLR : check treeSlab8LLLLLLR ⟨18500000000,21000000000,0,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LLLLLLRL,validSlab8LLLLLLRR⟩

def treeSlab8LLLLLL : Tree := .branch .b treeSlab8LLLLLLL treeSlab8LLLLLLR
theorem validSlab8LLLLLL : check treeSlab8LLLLLL ⟨16000000000,21000000000,0,125000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LLLLLLL,validSlab8LLLLLLR⟩

def treeSlab8LLLLL : Tree := .branch .a treeSlab8LLLLLL treeSlab8LLLLLR
theorem validSlab8LLLLL : check treeSlab8LLLLL ⟨16000000000,21000000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LLLLLL,validSlab8LLLLLR⟩

def treeSlab8LLLL : Tree := .branch .h treeSlab8LLLLL treeSlab8LLLLR
theorem validSlab8LLLL : check treeSlab8LLLL ⟨16000000000,21000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LLLLL,validSlab8LLLLR⟩

def treeSlab8LLL : Tree := .branch .a treeSlab8LLLL treeSlab8LLLR
theorem validSlab8LLL : check treeSlab8LLL ⟨16000000000,21000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LLLL,validSlab8LLLR⟩

def treeSlab8LL : Tree := .branch .h treeSlab8LLL treeSlab8LLR
theorem validSlab8LL : check treeSlab8LL ⟨16000000000,21000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LLL,validSlab8LLR⟩

def treeSlab8L : Tree := .branch .a treeSlab8LL treeSlab8LR
theorem validSlab8L : check treeSlab8L ⟨16000000000,21000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8LL,validSlab8LR⟩

def treeSlab8 : Tree := .branch .h treeSlab8L treeSlab8R
theorem validSlab8 : check treeSlab8 ⟨16000000000,21000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab8L,validSlab8R⟩

def treeSlab9LLLLLLLLLLL : Tree := .branch .b treeSlab9LLLLLLLLLLLL treeSlab9LLLLLLLLLLLR
theorem validSlab9LLLLLLLLLLL : check treeSlab9LLLLLLLLLLL ⟨21000000000,25125000000,0,62500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLLLLL,validSlab9LLLLLLLLLLLR⟩

def treeSlab9LLLLLLLLLL : Tree := .branch .a treeSlab9LLLLLLLLLLL treeSlab9LLLLLLLLLLR
theorem validSlab9LLLLLLLLLL : check treeSlab9LLLLLLLLLL ⟨21000000000,25125000000,0,62500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLLLL,validSlab9LLLLLLLLLLR⟩

def treeSlab9LLLLLLLLL : Tree := .branch .h treeSlab9LLLLLLLLLL treeSlab9LLLLLLLLLR
theorem validSlab9LLLLLLLLL : check treeSlab9LLLLLLLLL ⟨21000000000,25125000000,0,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLLL,validSlab9LLLLLLLLLR⟩

def treeSlab9LLLLLLLLRLL : Tree := .branch .b treeSlab9LLLLLLLLRLLL treeSlab9LLLLLLLLRLLR
theorem validSlab9LLLLLLLLRLL : check treeSlab9LLLLLLLLRLL ⟨25125000000,29250000000,0,62500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLRLLL,validSlab9LLLLLLLLRLLR⟩

def treeSlab9LLLLLLLLRL : Tree := .branch .a treeSlab9LLLLLLLLRLL treeSlab9LLLLLLLLRLR
theorem validSlab9LLLLLLLLRL : check treeSlab9LLLLLLLLRL ⟨25125000000,29250000000,0,62500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLRLL,validSlab9LLLLLLLLRLR⟩

def treeSlab9LLLLLLLLRRL : Tree := .branch .b treeSlab9LLLLLLLLRRLL treeSlab9LLLLLLLLRRLR
theorem validSlab9LLLLLLLLRRL : check treeSlab9LLLLLLLLRRL ⟨25125000000,29250000000,62500000,125000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLRRLL,validSlab9LLLLLLLLRRLR⟩

def treeSlab9LLLLLLLLRR : Tree := .branch .a treeSlab9LLLLLLLLRRL treeSlab9LLLLLLLLRRR
theorem validSlab9LLLLLLLLRR : check treeSlab9LLLLLLLLRR ⟨25125000000,29250000000,62500000,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLRRL,validSlab9LLLLLLLLRRR⟩

def treeSlab9LLLLLLLLR : Tree := .branch .h treeSlab9LLLLLLLLRL treeSlab9LLLLLLLLRR
theorem validSlab9LLLLLLLLR : check treeSlab9LLLLLLLLR ⟨25125000000,29250000000,0,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLRL,validSlab9LLLLLLLLRR⟩

def treeSlab9LLLLLLLL : Tree := .branch .b treeSlab9LLLLLLLLL treeSlab9LLLLLLLLR
theorem validSlab9LLLLLLLL : check treeSlab9LLLLLLLL ⟨21000000000,29250000000,0,125000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLLL,validSlab9LLLLLLLLR⟩

def treeSlab9LLLLLLL : Tree := .branch .a treeSlab9LLLLLLLL treeSlab9LLLLLLLR
theorem validSlab9LLLLLLL : check treeSlab9LLLLLLL ⟨21000000000,29250000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLLL,validSlab9LLLLLLLR⟩

def treeSlab9LLLLLLRLRL : Tree := .branch .a treeSlab9LLLLLLRLRLL treeSlab9LLLLLLRLRLR
theorem validSlab9LLLLLLRLRL : check treeSlab9LLLLLLRLRL ⟨25125000000,29250000000,125000000,187500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLRLRLL,validSlab9LLLLLLRLRLR⟩

def treeSlab9LLLLLLRLR : Tree := .branch .h treeSlab9LLLLLLRLRL treeSlab9LLLLLLRLRR
theorem validSlab9LLLLLLRLR : check treeSlab9LLLLLLRLR ⟨25125000000,29250000000,125000000,250000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLRLRL,validSlab9LLLLLLRLRR⟩

def treeSlab9LLLLLLRL : Tree := .branch .b treeSlab9LLLLLLRLL treeSlab9LLLLLLRLR
theorem validSlab9LLLLLLRL : check treeSlab9LLLLLLRL ⟨21000000000,29250000000,125000000,250000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLRLL,validSlab9LLLLLLRLR⟩

def treeSlab9LLLLLLR : Tree := .branch .a treeSlab9LLLLLLRL treeSlab9LLLLLLRR
theorem validSlab9LLLLLLR : check treeSlab9LLLLLLR ⟨21000000000,29250000000,125000000,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLRL,validSlab9LLLLLLRR⟩

def treeSlab9LLLLLL : Tree := .branch .h treeSlab9LLLLLLL treeSlab9LLLLLLR
theorem validSlab9LLLLLL : check treeSlab9LLLLLL ⟨21000000000,29250000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLLL,validSlab9LLLLLLR⟩

def treeSlab9LLLLLRLLLLL : Tree := .branch .b treeSlab9LLLLLRLLLLLL treeSlab9LLLLLRLLLLLR
theorem validSlab9LLLLLRLLLLL : check treeSlab9LLLLLRLLLLL ⟨29250000000,33375000000,0,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLLLLL,validSlab9LLLLLRLLLLLR⟩

def treeSlab9LLLLLRLLLLRLR : Tree := .branch .j treeSlab9LLLLLRLLLLRLRL treeSlab9LLLLLRLLLLRLRR
theorem validSlab9LLLLLRLLLLRLR : check treeSlab9LLLLLRLLLLRLR ⟨33375000000,37500000000,0,31250000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLLLRLRL,validSlab9LLLLLRLLLLRLRR⟩

def treeSlab9LLLLLRLLLLRL : Tree := .branch .a treeSlab9LLLLLRLLLLRLL treeSlab9LLLLLRLLLLRLR
theorem validSlab9LLLLLRLLLLRL : check treeSlab9LLLLLRLLLLRL ⟨33375000000,37500000000,0,31250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLLLRLL,validSlab9LLLLLRLLLLRLR⟩

def treeSlab9LLLLLRLLLLR : Tree := .branch .h treeSlab9LLLLLRLLLLRL treeSlab9LLLLLRLLLLRR
theorem validSlab9LLLLLRLLLLR : check treeSlab9LLLLLRLLLLR ⟨33375000000,37500000000,0,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLLLRL,validSlab9LLLLLRLLLLRR⟩

def treeSlab9LLLLLRLLLL : Tree := .branch .b treeSlab9LLLLLRLLLLL treeSlab9LLLLLRLLLLR
theorem validSlab9LLLLLRLLLL : check treeSlab9LLLLLRLLLL ⟨29250000000,37500000000,0,62500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLLLL,validSlab9LLLLLRLLLLR⟩

def treeSlab9LLLLLRLLL : Tree := .branch .a treeSlab9LLLLLRLLLL treeSlab9LLLLLRLLLR
theorem validSlab9LLLLLRLLL : check treeSlab9LLLLLRLLL ⟨29250000000,37500000000,0,62500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLLL,validSlab9LLLLLRLLLR⟩

def treeSlab9LLLLLRLLRLL : Tree := .branch .b treeSlab9LLLLLRLLRLLL treeSlab9LLLLLRLLRLLR
theorem validSlab9LLLLLRLLRLL : check treeSlab9LLLLLRLLRLL ⟨29250000000,33375000000,62500000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLRLLL,validSlab9LLLLLRLLRLLR⟩

def treeSlab9LLLLLRLLRL : Tree := .branch .b treeSlab9LLLLLRLLRLL treeSlab9LLLLLRLLRLR
theorem validSlab9LLLLLRLLRL : check treeSlab9LLLLLRLLRL ⟨29250000000,37500000000,62500000,125000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLRLL,validSlab9LLLLLRLLRLR⟩

def treeSlab9LLLLLRLLR : Tree := .branch .a treeSlab9LLLLLRLLRL treeSlab9LLLLLRLLRR
theorem validSlab9LLLLLRLLR : check treeSlab9LLLLLRLLR ⟨29250000000,37500000000,62500000,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLRL,validSlab9LLLLLRLLRR⟩

def treeSlab9LLLLLRLL : Tree := .branch .h treeSlab9LLLLLRLLL treeSlab9LLLLLRLLR
theorem validSlab9LLLLLRLL : check treeSlab9LLLLLRLL ⟨29250000000,37500000000,0,125000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLLL,validSlab9LLLLLRLLR⟩

def treeSlab9LLLLLRL : Tree := .branch .a treeSlab9LLLLLRLL treeSlab9LLLLLRLR
theorem validSlab9LLLLLRL : check treeSlab9LLLLLRL ⟨29250000000,37500000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRLL,validSlab9LLLLLRLR⟩

def treeSlab9LLLLLRRLLLL : Tree := .branch .b treeSlab9LLLLLRRLLLLL treeSlab9LLLLLRRLLLLR
theorem validSlab9LLLLLRRLLLL : check treeSlab9LLLLLRRLLLL ⟨29250000000,33375000000,125000000,187500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLLLLL,validSlab9LLLLLRRLLLLR⟩

def treeSlab9LLLLLRRLLL : Tree := .branch .b treeSlab9LLLLLRRLLLL treeSlab9LLLLLRRLLLR
theorem validSlab9LLLLLRRLLL : check treeSlab9LLLLLRRLLL ⟨29250000000,37500000000,125000000,187500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLLLL,validSlab9LLLLLRRLLLR⟩

def treeSlab9LLLLLRRLL : Tree := .branch .a treeSlab9LLLLLRRLLL treeSlab9LLLLLRRLLR
theorem validSlab9LLLLLRRLL : check treeSlab9LLLLLRRLL ⟨29250000000,37500000000,125000000,187500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLLL,validSlab9LLLLLRRLLR⟩

def treeSlab9LLLLLRRLRLL : Tree := .branch .b treeSlab9LLLLLRRLRLLL treeSlab9LLLLLRRLRLLR
theorem validSlab9LLLLLRRLRLL : check treeSlab9LLLLLRRLRLL ⟨29250000000,33375000000,187500000,250000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLRLLL,validSlab9LLLLLRRLRLLR⟩

def treeSlab9LLLLLRRLRL : Tree := .branch .b treeSlab9LLLLLRRLRLL treeSlab9LLLLLRRLRLR
theorem validSlab9LLLLLRRLRL : check treeSlab9LLLLLRRLRL ⟨29250000000,37500000000,187500000,250000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLRLL,validSlab9LLLLLRRLRLR⟩

def treeSlab9LLLLLRRLR : Tree := .branch .a treeSlab9LLLLLRRLRL treeSlab9LLLLLRRLRR
theorem validSlab9LLLLLRRLR : check treeSlab9LLLLLRRLR ⟨29250000000,37500000000,187500000,250000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLRL,validSlab9LLLLLRRLRR⟩

def treeSlab9LLLLLRRL : Tree := .branch .h treeSlab9LLLLLRRLL treeSlab9LLLLLRRLR
theorem validSlab9LLLLLRRL : check treeSlab9LLLLLRRL ⟨29250000000,37500000000,125000000,250000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRLL,validSlab9LLLLLRRLR⟩

def treeSlab9LLLLLRR : Tree := .branch .a treeSlab9LLLLLRRL treeSlab9LLLLLRRR
theorem validSlab9LLLLLRR : check treeSlab9LLLLLRR ⟨29250000000,37500000000,125000000,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRRL,validSlab9LLLLLRRR⟩

def treeSlab9LLLLLR : Tree := .branch .h treeSlab9LLLLLRL treeSlab9LLLLLRR
theorem validSlab9LLLLLR : check treeSlab9LLLLLR ⟨29250000000,37500000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLRL,validSlab9LLLLLRR⟩

def treeSlab9LLLLL : Tree := .branch .b treeSlab9LLLLLL treeSlab9LLLLLR
theorem validSlab9LLLLL : check treeSlab9LLLLL ⟨21000000000,37500000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLLL,validSlab9LLLLLR⟩

def treeSlab9LLLLRLLLLLLLRL : Tree := .branch .b treeSlab9LLLLRLLLLLLLRLL treeSlab9LLLLRLLLLLLLRLR
theorem validSlab9LLLLRLLLLLLLRL : check treeSlab9LLLLRLLLLLLLRL ⟨37500000000,41625000000,0,31250000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLLLRLL,validSlab9LLLLRLLLLLLLRLR⟩

def treeSlab9LLLLRLLLLLLLR : Tree := .branch .j treeSlab9LLLLRLLLLLLLRL treeSlab9LLLLRLLLLLLLRR
theorem validSlab9LLLLRLLLLLLLR : check treeSlab9LLLLRLLLLLLLR ⟨37500000000,41625000000,0,31250000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLLLRL,validSlab9LLLLRLLLLLLLRR⟩

def treeSlab9LLLLRLLLLLLL : Tree := .branch .a treeSlab9LLLLRLLLLLLLL treeSlab9LLLLRLLLLLLLR
theorem validSlab9LLLLRLLLLLLL : check treeSlab9LLLLRLLLLLLL ⟨37500000000,41625000000,0,31250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLLLL,validSlab9LLLLRLLLLLLLR⟩

def treeSlab9LLLLRLLLLLLRR : Tree := .branch .j treeSlab9LLLLRLLLLLLRRL treeSlab9LLLLRLLLLLLRRR
theorem validSlab9LLLLRLLLLLLRR : check treeSlab9LLLLRLLLLLLRR ⟨37500000000,41625000000,31250000,62500000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLLRRL,validSlab9LLLLRLLLLLLRRR⟩

def treeSlab9LLLLRLLLLLLR : Tree := .branch .a treeSlab9LLLLRLLLLLLRL treeSlab9LLLLRLLLLLLRR
theorem validSlab9LLLLRLLLLLLR : check treeSlab9LLLLRLLLLLLR ⟨37500000000,41625000000,31250000,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLLRL,validSlab9LLLLRLLLLLLRR⟩

def treeSlab9LLLLRLLLLLL : Tree := .branch .h treeSlab9LLLLRLLLLLLL treeSlab9LLLLRLLLLLLR
theorem validSlab9LLLLRLLLLLL : check treeSlab9LLLLRLLLLLL ⟨37500000000,41625000000,0,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLLL,validSlab9LLLLRLLLLLLR⟩

def treeSlab9LLLLRLLLLLRLL : Tree := .branch .b treeSlab9LLLLRLLLLLRLLL treeSlab9LLLLRLLLLLRLLR
theorem validSlab9LLLLRLLLLLRLL : check treeSlab9LLLLRLLLLLRLL ⟨41625000000,45750000000,0,31250000,0,31250000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRLLL,validSlab9LLLLRLLLLLRLLR⟩

def treeSlab9LLLLRLLLLLRLRL : Tree := .branch .b treeSlab9LLLLRLLLLLRLRLL treeSlab9LLLLRLLLLLRLRLR
theorem validSlab9LLLLRLLLLLRLRL : check treeSlab9LLLLRLLLLLRLRL ⟨41625000000,45750000000,0,31250000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRLRLL,validSlab9LLLLRLLLLLRLRLR⟩

def treeSlab9LLLLRLLLLLRLR : Tree := .branch .j treeSlab9LLLLRLLLLLRLRL treeSlab9LLLLRLLLLLRLRR
theorem validSlab9LLLLRLLLLLRLR : check treeSlab9LLLLRLLLLLRLR ⟨41625000000,45750000000,0,31250000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRLRL,validSlab9LLLLRLLLLLRLRR⟩

def treeSlab9LLLLRLLLLLRL : Tree := .branch .a treeSlab9LLLLRLLLLLRLL treeSlab9LLLLRLLLLLRLR
theorem validSlab9LLLLRLLLLLRL : check treeSlab9LLLLRLLLLLRL ⟨41625000000,45750000000,0,31250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRLL,validSlab9LLLLRLLLLLRLR⟩

def treeSlab9LLLLRLLLLLRRRL : Tree := .branch .b treeSlab9LLLLRLLLLLRRRLL treeSlab9LLLLRLLLLLRRRLR
theorem validSlab9LLLLRLLLLLRRRL : check treeSlab9LLLLRLLLLLRRRL ⟨41625000000,45750000000,31250000,62500000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRRRLL,validSlab9LLLLRLLLLLRRRLR⟩

def treeSlab9LLLLRLLLLLRRR : Tree := .branch .j treeSlab9LLLLRLLLLLRRRL treeSlab9LLLLRLLLLLRRRR
theorem validSlab9LLLLRLLLLLRRR : check treeSlab9LLLLRLLLLLRRR ⟨41625000000,45750000000,31250000,62500000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRRRL,validSlab9LLLLRLLLLLRRRR⟩

def treeSlab9LLLLRLLLLLRR : Tree := .branch .a treeSlab9LLLLRLLLLLRRL treeSlab9LLLLRLLLLLRRR
theorem validSlab9LLLLRLLLLLRR : check treeSlab9LLLLRLLLLLRR ⟨41625000000,45750000000,31250000,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRRL,validSlab9LLLLRLLLLLRRR⟩

def treeSlab9LLLLRLLLLLR : Tree := .branch .h treeSlab9LLLLRLLLLLRL treeSlab9LLLLRLLLLLRR
theorem validSlab9LLLLRLLLLLR : check treeSlab9LLLLRLLLLLR ⟨41625000000,45750000000,0,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLRL,validSlab9LLLLRLLLLLRR⟩

def treeSlab9LLLLRLLLLL : Tree := .branch .b treeSlab9LLLLRLLLLLL treeSlab9LLLLRLLLLLR
theorem validSlab9LLLLRLLLLL : check treeSlab9LLLLRLLLLL ⟨37500000000,45750000000,0,62500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLLL,validSlab9LLLLRLLLLLR⟩

def treeSlab9LLLLRLLLL : Tree := .branch .a treeSlab9LLLLRLLLLL treeSlab9LLLLRLLLLR
theorem validSlab9LLLLRLLLL : check treeSlab9LLLLRLLLL ⟨37500000000,45750000000,0,62500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLLL,validSlab9LLLLRLLLLR⟩

def treeSlab9LLLLRLLLRLL : Tree := .branch .h treeSlab9LLLLRLLLRLLL treeSlab9LLLLRLLLRLLR
theorem validSlab9LLLLRLLLRLL : check treeSlab9LLLLRLLLRLL ⟨37500000000,41625000000,62500000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRLLL,validSlab9LLLLRLLLRLLR⟩

def treeSlab9LLLLRLLLRLRLR : Tree := .branch .j treeSlab9LLLLRLLLRLRLRL treeSlab9LLLLRLLLRLRLRR
theorem validSlab9LLLLRLLLRLRLR : check treeSlab9LLLLRLLLRLRLR ⟨41625000000,45750000000,62500000,93750000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRLRLRL,validSlab9LLLLRLLLRLRLRR⟩

def treeSlab9LLLLRLLLRLRL : Tree := .branch .a treeSlab9LLLLRLLLRLRLL treeSlab9LLLLRLLLRLRLR
theorem validSlab9LLLLRLLLRLRL : check treeSlab9LLLLRLLLRLRL ⟨41625000000,45750000000,62500000,93750000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRLRLL,validSlab9LLLLRLLLRLRLR⟩

def treeSlab9LLLLRLLLRLRR : Tree := .branch .a treeSlab9LLLLRLLLRLRRL treeSlab9LLLLRLLLRLRRR
theorem validSlab9LLLLRLLLRLRR : check treeSlab9LLLLRLLLRLRR ⟨41625000000,45750000000,93750000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRLRRL,validSlab9LLLLRLLLRLRRR⟩

def treeSlab9LLLLRLLLRLR : Tree := .branch .h treeSlab9LLLLRLLLRLRL treeSlab9LLLLRLLLRLRR
theorem validSlab9LLLLRLLLRLR : check treeSlab9LLLLRLLLRLR ⟨41625000000,45750000000,62500000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRLRL,validSlab9LLLLRLLLRLRR⟩

def treeSlab9LLLLRLLLRL : Tree := .branch .b treeSlab9LLLLRLLLRLL treeSlab9LLLLRLLLRLR
theorem validSlab9LLLLRLLLRL : check treeSlab9LLLLRLLLRL ⟨37500000000,45750000000,62500000,125000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRLL,validSlab9LLLLRLLLRLR⟩

def treeSlab9LLLLRLLLR : Tree := .branch .a treeSlab9LLLLRLLLRL treeSlab9LLLLRLLLRR
theorem validSlab9LLLLRLLLR : check treeSlab9LLLLRLLLR ⟨37500000000,45750000000,62500000,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLRL,validSlab9LLLLRLLLRR⟩

def treeSlab9LLLLRLLL : Tree := .branch .h treeSlab9LLLLRLLLL treeSlab9LLLLRLLLR
theorem validSlab9LLLLRLLL : check treeSlab9LLLLRLLL ⟨37500000000,45750000000,0,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLLL,validSlab9LLLLRLLLR⟩

def treeSlab9LLLLRLLRLLLLL : Tree := .branch .b treeSlab9LLLLRLLRLLLLLL treeSlab9LLLLRLLRLLLLLR
theorem validSlab9LLLLRLLRLLLLL : check treeSlab9LLLLRLLRLLLLL ⟨45750000000,49875000000,0,31250000,0,31250000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLLLL,validSlab9LLLLRLLRLLLLLR⟩

def treeSlab9LLLLRLLRLLLLRL : Tree := .branch .b treeSlab9LLLLRLLRLLLLRLL treeSlab9LLLLRLLRLLLLRLR
theorem validSlab9LLLLRLLRLLLLRL : check treeSlab9LLLLRLLRLLLLRL ⟨45750000000,49875000000,0,31250000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLLRLL,validSlab9LLLLRLLRLLLLRLR⟩

def treeSlab9LLLLRLLRLLLLR : Tree := .branch .j treeSlab9LLLLRLLRLLLLRL treeSlab9LLLLRLLRLLLLRR
theorem validSlab9LLLLRLLRLLLLR : check treeSlab9LLLLRLLRLLLLR ⟨45750000000,49875000000,0,31250000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLLRL,validSlab9LLLLRLLRLLLLRR⟩

def treeSlab9LLLLRLLRLLLL : Tree := .branch .a treeSlab9LLLLRLLRLLLLL treeSlab9LLLLRLLRLLLLR
theorem validSlab9LLLLRLLRLLLL : check treeSlab9LLLLRLLRLLLL ⟨45750000000,49875000000,0,31250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLLL,validSlab9LLLLRLLRLLLLR⟩

def treeSlab9LLLLRLLRLLLRL : Tree := .branch .b treeSlab9LLLLRLLRLLLRLL treeSlab9LLLLRLLRLLLRLR
theorem validSlab9LLLLRLLRLLLRL : check treeSlab9LLLLRLLRLLLRL ⟨45750000000,49875000000,31250000,62500000,0,31250000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLRLL,validSlab9LLLLRLLRLLLRLR⟩

def treeSlab9LLLLRLLRLLLRRL : Tree := .branch .b treeSlab9LLLLRLLRLLLRRLL treeSlab9LLLLRLLRLLLRRLR
theorem validSlab9LLLLRLLRLLLRRL : check treeSlab9LLLLRLLRLLLRRL ⟨45750000000,49875000000,31250000,62500000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLRRLL,validSlab9LLLLRLLRLLLRRLR⟩

def treeSlab9LLLLRLLRLLLRR : Tree := .branch .j treeSlab9LLLLRLLRLLLRRL treeSlab9LLLLRLLRLLLRRR
theorem validSlab9LLLLRLLRLLLRR : check treeSlab9LLLLRLLRLLLRR ⟨45750000000,49875000000,31250000,62500000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLRRL,validSlab9LLLLRLLRLLLRRR⟩

def treeSlab9LLLLRLLRLLLR : Tree := .branch .a treeSlab9LLLLRLLRLLLRL treeSlab9LLLLRLLRLLLRR
theorem validSlab9LLLLRLLRLLLR : check treeSlab9LLLLRLLRLLLR ⟨45750000000,49875000000,31250000,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLRL,validSlab9LLLLRLLRLLLRR⟩

def treeSlab9LLLLRLLRLLL : Tree := .branch .h treeSlab9LLLLRLLRLLLL treeSlab9LLLLRLLRLLLR
theorem validSlab9LLLLRLLRLLL : check treeSlab9LLLLRLLRLLL ⟨45750000000,49875000000,0,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLLL,validSlab9LLLLRLLRLLLR⟩

def treeSlab9LLLLRLLRLLRLL : Tree := .branch .b treeSlab9LLLLRLLRLLRLLL treeSlab9LLLLRLLRLLRLLR
theorem validSlab9LLLLRLLRLLRLL : check treeSlab9LLLLRLLRLLRLL ⟨49875000000,54000000000,0,31250000,0,31250000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRLLL,validSlab9LLLLRLLRLLRLLR⟩

def treeSlab9LLLLRLLRLLRLRL : Tree := .branch .b treeSlab9LLLLRLLRLLRLRLL treeSlab9LLLLRLLRLLRLRLR
theorem validSlab9LLLLRLLRLLRLRL : check treeSlab9LLLLRLLRLLRLRL ⟨49875000000,54000000000,0,31250000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRLRLL,validSlab9LLLLRLLRLLRLRLR⟩

def treeSlab9LLLLRLLRLLRLR : Tree := .branch .j treeSlab9LLLLRLLRLLRLRL treeSlab9LLLLRLLRLLRLRR
theorem validSlab9LLLLRLLRLLRLR : check treeSlab9LLLLRLLRLLRLR ⟨49875000000,54000000000,0,31250000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRLRL,validSlab9LLLLRLLRLLRLRR⟩

def treeSlab9LLLLRLLRLLRL : Tree := .branch .a treeSlab9LLLLRLLRLLRLL treeSlab9LLLLRLLRLLRLR
theorem validSlab9LLLLRLLRLLRL : check treeSlab9LLLLRLLRLLRL ⟨49875000000,54000000000,0,31250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRLL,validSlab9LLLLRLLRLLRLR⟩

def treeSlab9LLLLRLLRLLRRL : Tree := .branch .b treeSlab9LLLLRLLRLLRRLL treeSlab9LLLLRLLRLLRRLR
theorem validSlab9LLLLRLLRLLRRL : check treeSlab9LLLLRLLRLLRRL ⟨49875000000,54000000000,31250000,62500000,0,31250000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRRLL,validSlab9LLLLRLLRLLRRLR⟩

def treeSlab9LLLLRLLRLLRRRL : Tree := .branch .b treeSlab9LLLLRLLRLLRRRLL treeSlab9LLLLRLLRLLRRRLR
theorem validSlab9LLLLRLLRLLRRRL : check treeSlab9LLLLRLLRLLRRRL ⟨49875000000,54000000000,31250000,62500000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRRRLL,validSlab9LLLLRLLRLLRRRLR⟩

def treeSlab9LLLLRLLRLLRRR : Tree := .branch .j treeSlab9LLLLRLLRLLRRRL treeSlab9LLLLRLLRLLRRRR
theorem validSlab9LLLLRLLRLLRRR : check treeSlab9LLLLRLLRLLRRR ⟨49875000000,54000000000,31250000,62500000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRRRL,validSlab9LLLLRLLRLLRRRR⟩

def treeSlab9LLLLRLLRLLRR : Tree := .branch .a treeSlab9LLLLRLLRLLRRL treeSlab9LLLLRLLRLLRRR
theorem validSlab9LLLLRLLRLLRR : check treeSlab9LLLLRLLRLLRR ⟨49875000000,54000000000,31250000,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRRL,validSlab9LLLLRLLRLLRRR⟩

def treeSlab9LLLLRLLRLLR : Tree := .branch .h treeSlab9LLLLRLLRLLRL treeSlab9LLLLRLLRLLRR
theorem validSlab9LLLLRLLRLLR : check treeSlab9LLLLRLLRLLR ⟨49875000000,54000000000,0,62500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLRL,validSlab9LLLLRLLRLLRR⟩

def treeSlab9LLLLRLLRLL : Tree := .branch .b treeSlab9LLLLRLLRLLL treeSlab9LLLLRLLRLLR
theorem validSlab9LLLLRLLRLL : check treeSlab9LLLLRLLRLL ⟨45750000000,54000000000,0,62500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLLL,validSlab9LLLLRLLRLLR⟩

def treeSlab9LLLLRLLRL : Tree := .branch .a treeSlab9LLLLRLLRLL treeSlab9LLLLRLLRLR
theorem validSlab9LLLLRLLRL : check treeSlab9LLLLRLLRL ⟨45750000000,54000000000,0,62500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRLL,validSlab9LLLLRLLRLR⟩

def treeSlab9LLLLRLLRRLLLRL : Tree := .branch .b treeSlab9LLLLRLLRRLLLRLL treeSlab9LLLLRLLRRLLLRLR
theorem validSlab9LLLLRLLRRLLLRL : check treeSlab9LLLLRLLRRLLLRL ⟨45750000000,49875000000,62500000,93750000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLLLRLL,validSlab9LLLLRLLRRLLLRLR⟩

def treeSlab9LLLLRLLRRLLLR : Tree := .branch .j treeSlab9LLLLRLLRRLLLRL treeSlab9LLLLRLLRRLLLRR
theorem validSlab9LLLLRLLRRLLLR : check treeSlab9LLLLRLLRRLLLR ⟨45750000000,49875000000,62500000,93750000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLLLRL,validSlab9LLLLRLLRRLLLRR⟩

def treeSlab9LLLLRLLRRLLL : Tree := .branch .a treeSlab9LLLLRLLRRLLLL treeSlab9LLLLRLLRRLLLR
theorem validSlab9LLLLRLLRRLLL : check treeSlab9LLLLRLLRRLLL ⟨45750000000,49875000000,62500000,93750000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLLLL,validSlab9LLLLRLLRRLLLR⟩

def treeSlab9LLLLRLLRRLLRR : Tree := .branch .j treeSlab9LLLLRLLRRLLRRL treeSlab9LLLLRLLRRLLRRR
theorem validSlab9LLLLRLLRRLLRR : check treeSlab9LLLLRLLRRLLRR ⟨45750000000,49875000000,93750000,125000000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLLRRL,validSlab9LLLLRLLRRLLRRR⟩

def treeSlab9LLLLRLLRRLLR : Tree := .branch .a treeSlab9LLLLRLLRRLLRL treeSlab9LLLLRLLRRLLRR
theorem validSlab9LLLLRLLRRLLR : check treeSlab9LLLLRLLRRLLR ⟨45750000000,49875000000,93750000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLLRL,validSlab9LLLLRLLRRLLRR⟩

def treeSlab9LLLLRLLRRLL : Tree := .branch .h treeSlab9LLLLRLLRRLLL treeSlab9LLLLRLLRRLLR
theorem validSlab9LLLLRLLRRLL : check treeSlab9LLLLRLLRRLL ⟨45750000000,49875000000,62500000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLLL,validSlab9LLLLRLLRRLLR⟩

def treeSlab9LLLLRLLRRLRLL : Tree := .branch .b treeSlab9LLLLRLLRRLRLLL treeSlab9LLLLRLLRRLRLLR
theorem validSlab9LLLLRLLRRLRLL : check treeSlab9LLLLRLLRRLRLL ⟨49875000000,54000000000,62500000,93750000,0,31250000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRLLL,validSlab9LLLLRLLRRLRLLR⟩

def treeSlab9LLLLRLLRRLRLRL : Tree := .branch .b treeSlab9LLLLRLLRRLRLRLL treeSlab9LLLLRLLRRLRLRLR
theorem validSlab9LLLLRLLRRLRLRL : check treeSlab9LLLLRLLRRLRLRL ⟨49875000000,54000000000,62500000,93750000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRLRLL,validSlab9LLLLRLLRRLRLRLR⟩

def treeSlab9LLLLRLLRRLRLR : Tree := .branch .j treeSlab9LLLLRLLRRLRLRL treeSlab9LLLLRLLRRLRLRR
theorem validSlab9LLLLRLLRRLRLR : check treeSlab9LLLLRLLRRLRLR ⟨49875000000,54000000000,62500000,93750000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRLRL,validSlab9LLLLRLLRRLRLRR⟩

def treeSlab9LLLLRLLRRLRL : Tree := .branch .a treeSlab9LLLLRLLRRLRLL treeSlab9LLLLRLLRRLRLR
theorem validSlab9LLLLRLLRRLRL : check treeSlab9LLLLRLLRRLRL ⟨49875000000,54000000000,62500000,93750000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRLL,validSlab9LLLLRLLRRLRLR⟩

def treeSlab9LLLLRLLRRLRRRL : Tree := .branch .b treeSlab9LLLLRLLRRLRRRLL treeSlab9LLLLRLLRRLRRRLR
theorem validSlab9LLLLRLLRRLRRRL : check treeSlab9LLLLRLLRRLRRRL ⟨49875000000,54000000000,93750000,125000000,31250000,62500000,0,31250000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRRRLL,validSlab9LLLLRLLRRLRRRLR⟩

def treeSlab9LLLLRLLRRLRRR : Tree := .branch .j treeSlab9LLLLRLLRRLRRRL treeSlab9LLLLRLLRRLRRRR
theorem validSlab9LLLLRLLRRLRRR : check treeSlab9LLLLRLLRRLRRR ⟨49875000000,54000000000,93750000,125000000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRRRL,validSlab9LLLLRLLRRLRRRR⟩

def treeSlab9LLLLRLLRRLRR : Tree := .branch .a treeSlab9LLLLRLLRRLRRL treeSlab9LLLLRLLRRLRRR
theorem validSlab9LLLLRLLRRLRR : check treeSlab9LLLLRLLRRLRR ⟨49875000000,54000000000,93750000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRRL,validSlab9LLLLRLLRRLRRR⟩

def treeSlab9LLLLRLLRRLR : Tree := .branch .h treeSlab9LLLLRLLRRLRL treeSlab9LLLLRLLRRLRR
theorem validSlab9LLLLRLLRRLR : check treeSlab9LLLLRLLRRLR ⟨49875000000,54000000000,62500000,125000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLRL,validSlab9LLLLRLLRRLRR⟩

def treeSlab9LLLLRLLRRL : Tree := .branch .b treeSlab9LLLLRLLRRLL treeSlab9LLLLRLLRRLR
theorem validSlab9LLLLRLLRRL : check treeSlab9LLLLRLLRRL ⟨45750000000,54000000000,62500000,125000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRLL,validSlab9LLLLRLLRRLR⟩

def treeSlab9LLLLRLLRR : Tree := .branch .a treeSlab9LLLLRLLRRL treeSlab9LLLLRLLRRR
theorem validSlab9LLLLRLLRR : check treeSlab9LLLLRLLRR ⟨45750000000,54000000000,62500000,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRRL,validSlab9LLLLRLLRRR⟩

def treeSlab9LLLLRLLR : Tree := .branch .h treeSlab9LLLLRLLRL treeSlab9LLLLRLLRR
theorem validSlab9LLLLRLLR : check treeSlab9LLLLRLLR ⟨45750000000,54000000000,0,125000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLRL,validSlab9LLLLRLLRR⟩

def treeSlab9LLLLRLL : Tree := .branch .b treeSlab9LLLLRLLL treeSlab9LLLLRLLR
theorem validSlab9LLLLRLL : check treeSlab9LLLLRLL ⟨37500000000,54000000000,0,125000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLLL,validSlab9LLLLRLLR⟩

def treeSlab9LLLLRL : Tree := .branch .a treeSlab9LLLLRLL treeSlab9LLLLRLR
theorem validSlab9LLLLRL : check treeSlab9LLLLRL ⟨37500000000,54000000000,0,125000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRLL,validSlab9LLLLRLR⟩

def treeSlab9LLLLRRLLLL : Tree := .branch .b treeSlab9LLLLRRLLLLL treeSlab9LLLLRRLLLLR
theorem validSlab9LLLLRRLLLL : check treeSlab9LLLLRRLLLL ⟨37500000000,45750000000,125000000,187500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLLLLL,validSlab9LLLLRRLLLLR⟩

def treeSlab9LLLLRRLLL : Tree := .branch .a treeSlab9LLLLRRLLLL treeSlab9LLLLRRLLLR
theorem validSlab9LLLLRRLLL : check treeSlab9LLLLRRLLL ⟨37500000000,45750000000,125000000,187500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLLLL,validSlab9LLLLRRLLLR⟩

def treeSlab9LLLLRRLLRL : Tree := .branch .b treeSlab9LLLLRRLLRLL treeSlab9LLLLRRLLRLR
theorem validSlab9LLLLRRLLRL : check treeSlab9LLLLRRLLRL ⟨37500000000,45750000000,187500000,250000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLLRLL,validSlab9LLLLRRLLRLR⟩

def treeSlab9LLLLRRLLR : Tree := .branch .a treeSlab9LLLLRRLLRL treeSlab9LLLLRRLLRR
theorem validSlab9LLLLRRLLR : check treeSlab9LLLLRRLLR ⟨37500000000,45750000000,187500000,250000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLLRL,validSlab9LLLLRRLLRR⟩

def treeSlab9LLLLRRLL : Tree := .branch .h treeSlab9LLLLRRLLL treeSlab9LLLLRRLLR
theorem validSlab9LLLLRRLL : check treeSlab9LLLLRRLL ⟨37500000000,45750000000,125000000,250000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLLL,validSlab9LLLLRRLLR⟩

def treeSlab9LLLLRRLRLLLL : Tree := .branch .a treeSlab9LLLLRRLRLLLLL treeSlab9LLLLRRLRLLLLR
theorem validSlab9LLLLRRLRLLLL : check treeSlab9LLLLRRLRLLLL ⟨45750000000,49875000000,125000000,156250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLLLL,validSlab9LLLLRRLRLLLLR⟩

def treeSlab9LLLLRRLRLLL : Tree := .branch .h treeSlab9LLLLRRLRLLLL treeSlab9LLLLRRLRLLLR
theorem validSlab9LLLLRRLRLLL : check treeSlab9LLLLRRLRLLL ⟨45750000000,49875000000,125000000,187500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLLL,validSlab9LLLLRRLRLLLR⟩

def treeSlab9LLLLRRLRLLRLR : Tree := .branch .j treeSlab9LLLLRRLRLLRLRL treeSlab9LLLLRRLRLLRLRR
theorem validSlab9LLLLRRLRLLRLR : check treeSlab9LLLLRRLRLLRLR ⟨49875000000,54000000000,125000000,156250000,31250000,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLRLRL,validSlab9LLLLRRLRLLRLRR⟩

def treeSlab9LLLLRRLRLLRL : Tree := .branch .a treeSlab9LLLLRRLRLLRLL treeSlab9LLLLRRLRLLRLR
theorem validSlab9LLLLRRLRLLRL : check treeSlab9LLLLRRLRLLRL ⟨49875000000,54000000000,125000000,156250000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLRLL,validSlab9LLLLRRLRLLRLR⟩

def treeSlab9LLLLRRLRLLRR : Tree := .branch .a treeSlab9LLLLRRLRLLRRL treeSlab9LLLLRRLRLLRRR
theorem validSlab9LLLLRRLRLLRR : check treeSlab9LLLLRRLRLLRR ⟨49875000000,54000000000,156250000,187500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLRRL,validSlab9LLLLRRLRLLRRR⟩

def treeSlab9LLLLRRLRLLR : Tree := .branch .h treeSlab9LLLLRRLRLLRL treeSlab9LLLLRRLRLLRR
theorem validSlab9LLLLRRLRLLR : check treeSlab9LLLLRRLRLLR ⟨49875000000,54000000000,125000000,187500000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLRL,validSlab9LLLLRRLRLLRR⟩

def treeSlab9LLLLRRLRLL : Tree := .branch .b treeSlab9LLLLRRLRLLL treeSlab9LLLLRRLRLLR
theorem validSlab9LLLLRRLRLL : check treeSlab9LLLLRRLRLL ⟨45750000000,54000000000,125000000,187500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLLL,validSlab9LLLLRRLRLLR⟩

def treeSlab9LLLLRRLRL : Tree := .branch .a treeSlab9LLLLRRLRLL treeSlab9LLLLRRLRLR
theorem validSlab9LLLLRRLRL : check treeSlab9LLLLRRLRL ⟨45750000000,54000000000,125000000,187500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRLL,validSlab9LLLLRRLRLR⟩

def treeSlab9LLLLRRLRRLR : Tree := .branch .h treeSlab9LLLLRRLRRLRL treeSlab9LLLLRRLRRLRR
theorem validSlab9LLLLRRLRRLR : check treeSlab9LLLLRRLRRLR ⟨49875000000,54000000000,187500000,250000000,0,62500000,0,62500000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRRLRL,validSlab9LLLLRRLRRLRR⟩

def treeSlab9LLLLRRLRRL : Tree := .branch .b treeSlab9LLLLRRLRRLL treeSlab9LLLLRRLRRLR
theorem validSlab9LLLLRRLRRL : check treeSlab9LLLLRRLRRL ⟨45750000000,54000000000,187500000,250000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRRLL,validSlab9LLLLRRLRRLR⟩

def treeSlab9LLLLRRLRR : Tree := .branch .a treeSlab9LLLLRRLRRL treeSlab9LLLLRRLRRR
theorem validSlab9LLLLRRLRR : check treeSlab9LLLLRRLRR ⟨45750000000,54000000000,187500000,250000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRRL,validSlab9LLLLRRLRRR⟩

def treeSlab9LLLLRRLR : Tree := .branch .h treeSlab9LLLLRRLRL treeSlab9LLLLRRLRR
theorem validSlab9LLLLRRLR : check treeSlab9LLLLRRLR ⟨45750000000,54000000000,125000000,250000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLRL,validSlab9LLLLRRLRR⟩

def treeSlab9LLLLRRL : Tree := .branch .b treeSlab9LLLLRRLL treeSlab9LLLLRRLR
theorem validSlab9LLLLRRL : check treeSlab9LLLLRRL ⟨37500000000,54000000000,125000000,250000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRLL,validSlab9LLLLRRLR⟩

def treeSlab9LLLLRR : Tree := .branch .a treeSlab9LLLLRRL treeSlab9LLLLRRR
theorem validSlab9LLLLRR : check treeSlab9LLLLRR ⟨37500000000,54000000000,125000000,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRRL,validSlab9LLLLRRR⟩

def treeSlab9LLLLR : Tree := .branch .h treeSlab9LLLLRL treeSlab9LLLLRR
theorem validSlab9LLLLR : check treeSlab9LLLLR ⟨37500000000,54000000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLRL,validSlab9LLLLRR⟩

def treeSlab9LLLL : Tree := .branch .b treeSlab9LLLLL treeSlab9LLLLR
theorem validSlab9LLLL : check treeSlab9LLLL ⟨21000000000,54000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLLL,validSlab9LLLLR⟩

def treeSlab9LLL : Tree := .branch .a treeSlab9LLLL treeSlab9LLLR
theorem validSlab9LLL : check treeSlab9LLL ⟨21000000000,54000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLLL,validSlab9LLLR⟩

def treeSlab9LLRLLL : Tree := .branch .h treeSlab9LLRLLLL treeSlab9LLRLLLR
theorem validSlab9LLRLLL : check treeSlab9LLRLLL ⟨21000000000,29250000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLLL,validSlab9LLRLLLR⟩

def treeSlab9LLRLLRLLLL : Tree := .branch .b treeSlab9LLRLLRLLLLL treeSlab9LLRLLRLLLLR
theorem validSlab9LLRLLRLLLL : check treeSlab9LLRLLRLLLL ⟨29250000000,37500000000,250000000,312500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLRLLLLL,validSlab9LLRLLRLLLLR⟩

def treeSlab9LLRLLRLLL : Tree := .branch .a treeSlab9LLRLLRLLLL treeSlab9LLRLLRLLLR
theorem validSlab9LLRLLRLLL : check treeSlab9LLRLLRLLL ⟨29250000000,37500000000,250000000,312500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLRLLLL,validSlab9LLRLLRLLLR⟩

def treeSlab9LLRLLRLL : Tree := .branch .h treeSlab9LLRLLRLLL treeSlab9LLRLLRLLR
theorem validSlab9LLRLLRLL : check treeSlab9LLRLLRLL ⟨29250000000,37500000000,250000000,375000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLRLLL,validSlab9LLRLLRLLR⟩

def treeSlab9LLRLLRL : Tree := .branch .a treeSlab9LLRLLRLL treeSlab9LLRLLRLR
theorem validSlab9LLRLLRL : check treeSlab9LLRLLRL ⟨29250000000,37500000000,250000000,375000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLRLL,validSlab9LLRLLRLR⟩

def treeSlab9LLRLLR : Tree := .branch .h treeSlab9LLRLLRL treeSlab9LLRLLRR
theorem validSlab9LLRLLR : check treeSlab9LLRLLR ⟨29250000000,37500000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLRL,validSlab9LLRLLRR⟩

def treeSlab9LLRLL : Tree := .branch .b treeSlab9LLRLLL treeSlab9LLRLLR
theorem validSlab9LLRLL : check treeSlab9LLRLL ⟨21000000000,37500000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLLL,validSlab9LLRLLR⟩

def treeSlab9LLRLRLLLLL : Tree := .branch .b treeSlab9LLRLRLLLLLL treeSlab9LLRLRLLLLLR
theorem validSlab9LLRLRLLLLL : check treeSlab9LLRLRLLLLL ⟨37500000000,45750000000,250000000,312500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLLLLL,validSlab9LLRLRLLLLLR⟩

def treeSlab9LLRLRLLLL : Tree := .branch .a treeSlab9LLRLRLLLLL treeSlab9LLRLRLLLLR
theorem validSlab9LLRLRLLLL : check treeSlab9LLRLRLLLL ⟨37500000000,45750000000,250000000,312500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLLLL,validSlab9LLRLRLLLLR⟩

def treeSlab9LLRLRLLLRL : Tree := .branch .b treeSlab9LLRLRLLLRLL treeSlab9LLRLRLLLRLR
theorem validSlab9LLRLRLLLRL : check treeSlab9LLRLRLLLRL ⟨37500000000,45750000000,312500000,375000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLLRLL,validSlab9LLRLRLLLRLR⟩

def treeSlab9LLRLRLLLR : Tree := .branch .a treeSlab9LLRLRLLLRL treeSlab9LLRLRLLLRR
theorem validSlab9LLRLRLLLR : check treeSlab9LLRLRLLLR ⟨37500000000,45750000000,312500000,375000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLLRL,validSlab9LLRLRLLLRR⟩

def treeSlab9LLRLRLLL : Tree := .branch .h treeSlab9LLRLRLLLL treeSlab9LLRLRLLLR
theorem validSlab9LLRLRLLL : check treeSlab9LLRLRLLL ⟨37500000000,45750000000,250000000,375000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLLL,validSlab9LLRLRLLLR⟩

def treeSlab9LLRLRLLRLL : Tree := .branch .b treeSlab9LLRLRLLRLLL treeSlab9LLRLRLLRLLR
theorem validSlab9LLRLRLLRLL : check treeSlab9LLRLRLLRLL ⟨45750000000,54000000000,250000000,312500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLRLLL,validSlab9LLRLRLLRLLR⟩

def treeSlab9LLRLRLLRL : Tree := .branch .a treeSlab9LLRLRLLRLL treeSlab9LLRLRLLRLR
theorem validSlab9LLRLRLLRL : check treeSlab9LLRLRLLRL ⟨45750000000,54000000000,250000000,312500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLRLL,validSlab9LLRLRLLRLR⟩

def treeSlab9LLRLRLLRRL : Tree := .branch .b treeSlab9LLRLRLLRRLL treeSlab9LLRLRLLRRLR
theorem validSlab9LLRLRLLRRL : check treeSlab9LLRLRLLRRL ⟨45750000000,54000000000,312500000,375000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLRRLL,validSlab9LLRLRLLRRLR⟩

def treeSlab9LLRLRLLRR : Tree := .branch .a treeSlab9LLRLRLLRRL treeSlab9LLRLRLLRRR
theorem validSlab9LLRLRLLRR : check treeSlab9LLRLRLLRR ⟨45750000000,54000000000,312500000,375000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLRRL,validSlab9LLRLRLLRRR⟩

def treeSlab9LLRLRLLR : Tree := .branch .h treeSlab9LLRLRLLRL treeSlab9LLRLRLLRR
theorem validSlab9LLRLRLLR : check treeSlab9LLRLRLLR ⟨45750000000,54000000000,250000000,375000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLRL,validSlab9LLRLRLLRR⟩

def treeSlab9LLRLRLL : Tree := .branch .b treeSlab9LLRLRLLL treeSlab9LLRLRLLR
theorem validSlab9LLRLRLL : check treeSlab9LLRLRLL ⟨37500000000,54000000000,250000000,375000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLLL,validSlab9LLRLRLLR⟩

def treeSlab9LLRLRL : Tree := .branch .a treeSlab9LLRLRLL treeSlab9LLRLRLR
theorem validSlab9LLRLRL : check treeSlab9LLRLRL ⟨37500000000,54000000000,250000000,375000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRLL,validSlab9LLRLRLR⟩

def treeSlab9LLRLRRLLLL : Tree := .branch .b treeSlab9LLRLRRLLLLL treeSlab9LLRLRRLLLLR
theorem validSlab9LLRLRRLLLL : check treeSlab9LLRLRRLLLL ⟨37500000000,45750000000,375000000,437500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLLLLL,validSlab9LLRLRRLLLLR⟩

def treeSlab9LLRLRRLLL : Tree := .branch .a treeSlab9LLRLRRLLLL treeSlab9LLRLRRLLLR
theorem validSlab9LLRLRRLLL : check treeSlab9LLRLRRLLL ⟨37500000000,45750000000,375000000,437500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLLLL,validSlab9LLRLRRLLLR⟩

def treeSlab9LLRLRRLL : Tree := .branch .h treeSlab9LLRLRRLLL treeSlab9LLRLRRLLR
theorem validSlab9LLRLRRLL : check treeSlab9LLRLRRLL ⟨37500000000,45750000000,375000000,500000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLLL,validSlab9LLRLRRLLR⟩

def treeSlab9LLRLRRLRLL : Tree := .branch .b treeSlab9LLRLRRLRLLL treeSlab9LLRLRRLRLLR
theorem validSlab9LLRLRRLRLL : check treeSlab9LLRLRRLRLL ⟨45750000000,54000000000,375000000,437500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLRLLL,validSlab9LLRLRRLRLLR⟩

def treeSlab9LLRLRRLRL : Tree := .branch .a treeSlab9LLRLRRLRLL treeSlab9LLRLRRLRLR
theorem validSlab9LLRLRRLRL : check treeSlab9LLRLRRLRL ⟨45750000000,54000000000,375000000,437500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLRLL,validSlab9LLRLRRLRLR⟩

def treeSlab9LLRLRRLRRL : Tree := .branch .b treeSlab9LLRLRRLRRLL treeSlab9LLRLRRLRRLR
theorem validSlab9LLRLRRLRRL : check treeSlab9LLRLRRLRRL ⟨45750000000,54000000000,437500000,500000000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLRRLL,validSlab9LLRLRRLRRLR⟩

def treeSlab9LLRLRRLRR : Tree := .branch .a treeSlab9LLRLRRLRRL treeSlab9LLRLRRLRRR
theorem validSlab9LLRLRRLRR : check treeSlab9LLRLRRLRR ⟨45750000000,54000000000,437500000,500000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLRRL,validSlab9LLRLRRLRRR⟩

def treeSlab9LLRLRRLR : Tree := .branch .h treeSlab9LLRLRRLRL treeSlab9LLRLRRLRR
theorem validSlab9LLRLRRLR : check treeSlab9LLRLRRLR ⟨45750000000,54000000000,375000000,500000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLRL,validSlab9LLRLRRLRR⟩

def treeSlab9LLRLRRL : Tree := .branch .b treeSlab9LLRLRRLL treeSlab9LLRLRRLR
theorem validSlab9LLRLRRL : check treeSlab9LLRLRRL ⟨37500000000,54000000000,375000000,500000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRLL,validSlab9LLRLRRLR⟩

def treeSlab9LLRLRR : Tree := .branch .a treeSlab9LLRLRRL treeSlab9LLRLRRR
theorem validSlab9LLRLRR : check treeSlab9LLRLRR ⟨37500000000,54000000000,375000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRRL,validSlab9LLRLRRR⟩

def treeSlab9LLRLR : Tree := .branch .h treeSlab9LLRLRL treeSlab9LLRLRR
theorem validSlab9LLRLR : check treeSlab9LLRLR ⟨37500000000,54000000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLRL,validSlab9LLRLRR⟩

def treeSlab9LLRL : Tree := .branch .b treeSlab9LLRLL treeSlab9LLRLR
theorem validSlab9LLRL : check treeSlab9LLRL ⟨21000000000,54000000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRLL,validSlab9LLRLR⟩

def treeSlab9LLR : Tree := .branch .a treeSlab9LLRL treeSlab9LLRR
theorem validSlab9LLR : check treeSlab9LLR ⟨21000000000,54000000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLRL,validSlab9LLRR⟩

def treeSlab9LL : Tree := .branch .h treeSlab9LLL treeSlab9LLR
theorem validSlab9LL : check treeSlab9LL ⟨21000000000,54000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LLL,validSlab9LLR⟩

def treeSlab9L : Tree := .branch .a treeSlab9LL treeSlab9LR
theorem validSlab9L : check treeSlab9L ⟨21000000000,54000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9LL,validSlab9LR⟩

def treeSlab9RLLLL : Tree := .branch .b treeSlab9RLLLLL treeSlab9RLLLLR
theorem validSlab9RLLLL : check treeSlab9RLLLL ⟨21000000000,37500000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLLL,validSlab9RLLLLR⟩

def treeSlab9RLLLRLLRLL : Tree := .branch .b treeSlab9RLLLRLLRLLL treeSlab9RLLLRLLRLLR
theorem validSlab9RLLLRLLRLL : check treeSlab9RLLLRLLRLL ⟨45750000000,54000000000,500000000,562500000,0,62500000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRLLRLLL,validSlab9RLLLRLLRLLR⟩

def treeSlab9RLLLRLLRL : Tree := .branch .a treeSlab9RLLLRLLRLL treeSlab9RLLLRLLRLR
theorem validSlab9RLLLRLLRL : check treeSlab9RLLLRLLRL ⟨45750000000,54000000000,500000000,562500000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRLLRLL,validSlab9RLLLRLLRLR⟩

def treeSlab9RLLLRLLR : Tree := .branch .h treeSlab9RLLLRLLRL treeSlab9RLLLRLLRR
theorem validSlab9RLLLRLLR : check treeSlab9RLLLRLLR ⟨45750000000,54000000000,500000000,625000000,0,125000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRLLRL,validSlab9RLLLRLLRR⟩

def treeSlab9RLLLRLL : Tree := .branch .b treeSlab9RLLLRLLL treeSlab9RLLLRLLR
theorem validSlab9RLLLRLL : check treeSlab9RLLLRLL ⟨37500000000,54000000000,500000000,625000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRLLL,validSlab9RLLLRLLR⟩

def treeSlab9RLLLRL : Tree := .branch .a treeSlab9RLLLRLL treeSlab9RLLLRLR
theorem validSlab9RLLLRL : check treeSlab9RLLLRL ⟨37500000000,54000000000,500000000,625000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRLL,validSlab9RLLLRLR⟩

def treeSlab9RLLLRRL : Tree := .branch .b treeSlab9RLLLRRLL treeSlab9RLLLRRLR
theorem validSlab9RLLLRRL : check treeSlab9RLLLRRL ⟨37500000000,54000000000,625000000,750000000,0,125000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRRLL,validSlab9RLLLRRLR⟩

def treeSlab9RLLLRR : Tree := .branch .a treeSlab9RLLLRRL treeSlab9RLLLRRR
theorem validSlab9RLLLRR : check treeSlab9RLLLRR ⟨37500000000,54000000000,625000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRRL,validSlab9RLLLRRR⟩

def treeSlab9RLLLR : Tree := .branch .h treeSlab9RLLLRL treeSlab9RLLLRR
theorem validSlab9RLLLR : check treeSlab9RLLLR ⟨37500000000,54000000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLRL,validSlab9RLLLRR⟩

def treeSlab9RLLL : Tree := .branch .b treeSlab9RLLLL treeSlab9RLLLR
theorem validSlab9RLLL : check treeSlab9RLLL ⟨21000000000,54000000000,500000000,750000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLLL,validSlab9RLLLR⟩

def treeSlab9RLL : Tree := .branch .a treeSlab9RLLL treeSlab9RLLR
theorem validSlab9RLL : check treeSlab9RLL ⟨21000000000,54000000000,500000000,750000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLLL,validSlab9RLLR⟩

def treeSlab9RLRLR : Tree := .branch .h treeSlab9RLRLRL treeSlab9RLRLRR
theorem validSlab9RLRLR : check treeSlab9RLRLR ⟨37500000000,54000000000,750000000,1000000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLRLRL,validSlab9RLRLRR⟩

def treeSlab9RLRL : Tree := .branch .b treeSlab9RLRLL treeSlab9RLRLR
theorem validSlab9RLRL : check treeSlab9RLRL ⟨21000000000,54000000000,750000000,1000000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLRLL,validSlab9RLRLR⟩

def treeSlab9RLR : Tree := .branch .a treeSlab9RLRL treeSlab9RLRR
theorem validSlab9RLR : check treeSlab9RLR ⟨21000000000,54000000000,750000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLRL,validSlab9RLRR⟩

def treeSlab9RL : Tree := .branch .h treeSlab9RLL treeSlab9RLR
theorem validSlab9RL : check treeSlab9RL ⟨21000000000,54000000000,500000000,1000000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RLL,validSlab9RLR⟩

def treeSlab9R : Tree := .branch .a treeSlab9RL treeSlab9RR
theorem validSlab9R : check treeSlab9R ⟨21000000000,54000000000,500000000,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9RL,validSlab9RR⟩

def treeSlab9 : Tree := .branch .h treeSlab9L treeSlab9R
theorem validSlab9 : check treeSlab9 ⟨21000000000,54000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab9L,validSlab9R⟩


end VolumePaper.PairEnd.DirectCover.Onset.Data
