import VolumePaper.PairEndSuffixData0
import VolumePaper.PairEndSuffixData1
import VolumePaper.PairEndSuffixData2
import VolumePaper.PairEndSuffixData3
import VolumePaper.PairEndSuffixData4
import VolumePaper.PairEndSuffixData5
import VolumePaper.PairEndSuffixData6
import VolumePaper.PairEndSuffixData7
import VolumePaper.PairEndSuffixData8
import VolumePaper.PairEndSuffixData9
import VolumePaper.PairEndSuffixData10
import VolumePaper.PairEndSuffixData11
import VolumePaper.PairEndSuffixData12
import VolumePaper.PairEndSuffixData13
import VolumePaper.PairEndSuffixData14
import VolumePaper.PairEndSuffixData15
import VolumePaper.PairEndSuffixData16
import VolumePaper.PairEndSuffixData17
import VolumePaper.PairEndSuffixData18
import VolumePaper.PairEndSuffixData19
import VolumePaper.PairEndSuffixData20
import VolumePaper.PairEndSuffixData21
import VolumePaper.PairEndSuffixData22
import VolumePaper.PairEndSuffixData23

namespace VolumePaper.PairEnd.DirectCover.Suffix.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def treeSlab1LL : Tree := .branch .a treeSlab1LLL treeSlab1LLR
theorem validSlab1LL : check treeSlab1LL ⟨250000000,500000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LLL,validSlab1LLR⟩

def treeSlab1LRL : Tree := .branch .b treeSlab1LRLL treeSlab1LRLR
theorem validSlab1LRL : check treeSlab1LRL ⟨250000000,500000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRLL,validSlab1LRLR⟩

def treeSlab1LRRLRRLL : Tree := .branch .b treeSlab1LRRLRRLLL treeSlab1LRRLRRLLR
theorem validSlab1LRRLRRLL : check treeSlab1LRRLRRLL ⟨375000000,500000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRLLL,validSlab1LRRLRRLLR⟩

def treeSlab1LRRLRRL : Tree := .branch .j treeSlab1LRRLRRLL treeSlab1LRRLRRLR
theorem validSlab1LRRLRRL : check treeSlab1LRRLRRL ⟨375000000,500000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1LRRLRRLL,validSlab1LRRLRRLR⟩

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

def treeSlab1RLLR : Tree := .branch .h treeSlab1RLLRL treeSlab1RLLRR
theorem validSlab1RLLR : check treeSlab1RLLR ⟨375000000,500000000,500000000,750000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLRL,validSlab1RLLRR⟩

def treeSlab1RLL : Tree := .branch .b treeSlab1RLLL treeSlab1RLLR
theorem validSlab1RLL : check treeSlab1RLL ⟨250000000,500000000,500000000,750000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLLL,validSlab1RLLR⟩

def treeSlab1RLRLLL : Tree := .branch .j treeSlab1RLRLLLL treeSlab1RLRLLLR
theorem validSlab1RLRLLL : check treeSlab1RLRLLL ⟨250000000,375000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLLL,validSlab1RLRLLLR⟩

def treeSlab1RLRLL : Tree := .branch .h treeSlab1RLRLLL treeSlab1RLRLLR
theorem validSlab1RLRLL : check treeSlab1RLRLL ⟨250000000,375000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLLL,validSlab1RLRLLR⟩

def treeSlab1RLRLRLLL : Tree := .branch .b treeSlab1RLRLRLLLL treeSlab1RLRLRLLLR
theorem validSlab1RLRLRLLL : check treeSlab1RLRLRLLL ⟨375000000,500000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLLL,validSlab1RLRLRLLLR⟩

def treeSlab1RLRLRLLR : Tree := .branch .b treeSlab1RLRLRLLRL treeSlab1RLRLRLLRR
theorem validSlab1RLRLRLLR : check treeSlab1RLRLRLLR ⟨375000000,500000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLRL,validSlab1RLRLRLLRR⟩

def treeSlab1RLRLRLL : Tree := .branch .j treeSlab1RLRLRLLL treeSlab1RLRLRLLR
theorem validSlab1RLRLRLL : check treeSlab1RLRLRLL ⟨375000000,500000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLLL,validSlab1RLRLRLLR⟩

def treeSlab1RLRLRLR : Tree := .branch .j treeSlab1RLRLRLRL treeSlab1RLRLRLRR
theorem validSlab1RLRLRLR : check treeSlab1RLRLRLR ⟨375000000,500000000,500000000,625000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLRL,validSlab1RLRLRLRR⟩

def treeSlab1RLRLRL : Tree := .branch .a treeSlab1RLRLRLL treeSlab1RLRLRLR
theorem validSlab1RLRLRL : check treeSlab1RLRLRL ⟨375000000,500000000,500000000,625000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRLL,validSlab1RLRLRLR⟩

def treeSlab1RLRLRRLRL : Tree := .branch .h treeSlab1RLRLRRLRLL treeSlab1RLRLRRLRLR
theorem validSlab1RLRLRRLRL : check treeSlab1RLRLRRLRL ⟨375000000,437500000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRLL,validSlab1RLRLRRLRLR⟩

def treeSlab1RLRLRRLRR : Tree := .branch .h treeSlab1RLRLRRLRRL treeSlab1RLRLRRLRRR
theorem validSlab1RLRLRRLRR : check treeSlab1RLRLRRLRR ⟨437500000,500000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRRL,validSlab1RLRLRRLRRR⟩

def treeSlab1RLRLRRLR : Tree := .branch .b treeSlab1RLRLRRLRL treeSlab1RLRLRRLRR
theorem validSlab1RLRLRRLR : check treeSlab1RLRLRRLR ⟨375000000,500000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLRL,validSlab1RLRLRRLRR⟩

def treeSlab1RLRLRRL : Tree := .branch .j treeSlab1RLRLRRLL treeSlab1RLRLRRLR
theorem validSlab1RLRLRRL : check treeSlab1RLRLRRL ⟨375000000,500000000,625000000,750000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RLRLRRLL,validSlab1RLRLRRLR⟩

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

def treeSlab1RRR : Tree := .branch .j treeSlab1RRRL treeSlab1RRRR
theorem validSlab1RRR : check treeSlab1RRR ⟨250000000,500000000,750000000,1000000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRRL,validSlab1RRRR⟩

def treeSlab1RR : Tree := .branch .a treeSlab1RRL treeSlab1RRR
theorem validSlab1RR : check treeSlab1RR ⟨250000000,500000000,750000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RRL,validSlab1RRR⟩

def treeSlab1R : Tree := .branch .h treeSlab1RL treeSlab1RR
theorem validSlab1R : check treeSlab1R ⟨250000000,500000000,500000000,1000000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1RL,validSlab1RR⟩

def treeSlab1 : Tree := .branch .h treeSlab1L treeSlab1R
theorem validSlab1 : check treeSlab1 ⟨250000000,500000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab1L,validSlab1R⟩

def treeSlab2LLLLL : Tree := .branch .h treeSlab2LLLLLL treeSlab2LLLLLR
theorem validSlab2LLLLL : check treeSlab2LLLLL ⟨500000000,750000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLLL,validSlab2LLLLLR⟩

def treeSlab2LLLL : Tree := .branch .b treeSlab2LLLLL treeSlab2LLLLR
theorem validSlab2LLLL : check treeSlab2LLLL ⟨500000000,1000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLLL,validSlab2LLLLR⟩

def treeSlab2LLLRLLL : Tree := .branch .a treeSlab2LLLRLLLL treeSlab2LLLRLLLR
theorem validSlab2LLLRLLL : check treeSlab2LLLRLLL ⟨500000000,750000000,0,125000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLLL,validSlab2LLLRLLLR⟩

def treeSlab2LLLRLLRL : Tree := .branch .j treeSlab2LLLRLLRLL treeSlab2LLLRLLRLR
theorem validSlab2LLLRLLRL : check treeSlab2LLLRLLRL ⟨500000000,750000000,125000000,250000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRLL,validSlab2LLLRLLRLR⟩

def treeSlab2LLLRLLRR : Tree := .branch .j treeSlab2LLLRLLRRL treeSlab2LLLRLLRRR
theorem validSlab2LLLRLLRR : check treeSlab2LLLRLLRR ⟨500000000,750000000,125000000,250000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRRL,validSlab2LLLRLLRRR⟩

def treeSlab2LLLRLLR : Tree := .branch .a treeSlab2LLLRLLRL treeSlab2LLLRLLRR
theorem validSlab2LLLRLLR : check treeSlab2LLLRLLR ⟨500000000,750000000,125000000,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLRL,validSlab2LLLRLLRR⟩

def treeSlab2LLLRLL : Tree := .branch .h treeSlab2LLLRLLL treeSlab2LLLRLLR
theorem validSlab2LLLRLL : check treeSlab2LLLRLL ⟨500000000,750000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLLL,validSlab2LLLRLLR⟩

def treeSlab2LLLRLRL : Tree := .branch .a treeSlab2LLLRLRLL treeSlab2LLLRLRLR
theorem validSlab2LLLRLRL : check treeSlab2LLLRLRL ⟨750000000,1000000000,0,125000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRLL,validSlab2LLLRLRLR⟩

def treeSlab2LLLRLRR : Tree := .branch .a treeSlab2LLLRLRRL treeSlab2LLLRLRRR
theorem validSlab2LLLRLRR : check treeSlab2LLLRLRR ⟨750000000,1000000000,125000000,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRRL,validSlab2LLLRLRRR⟩

def treeSlab2LLLRLR : Tree := .branch .h treeSlab2LLLRLRL treeSlab2LLLRLRR
theorem validSlab2LLLRLR : check treeSlab2LLLRLR ⟨750000000,1000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLRL,validSlab2LLLRLRR⟩

def treeSlab2LLLRL : Tree := .branch .b treeSlab2LLLRLL treeSlab2LLLRLR
theorem validSlab2LLLRL : check treeSlab2LLLRL ⟨500000000,1000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRLL,validSlab2LLLRLR⟩

def treeSlab2LLLRRR : Tree := .branch .h treeSlab2LLLRRRL treeSlab2LLLRRRR
theorem validSlab2LLLRRR : check treeSlab2LLLRRR ⟨750000000,1000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRRRL,validSlab2LLLRRRR⟩

def treeSlab2LLLRR : Tree := .branch .b treeSlab2LLLRRL treeSlab2LLLRRR
theorem validSlab2LLLRR : check treeSlab2LLLRR ⟨500000000,1000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRRL,validSlab2LLLRRR⟩

def treeSlab2LLLR : Tree := .branch .j treeSlab2LLLRL treeSlab2LLLRR
theorem validSlab2LLLR : check treeSlab2LLLR ⟨500000000,1000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLRL,validSlab2LLLRR⟩

def treeSlab2LLL : Tree := .branch .a treeSlab2LLLL treeSlab2LLLR
theorem validSlab2LLL : check treeSlab2LLL ⟨500000000,1000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLLL,validSlab2LLLR⟩

def treeSlab2LLRLLLR : Tree := .branch .j treeSlab2LLRLLLRL treeSlab2LLRLLLRR
theorem validSlab2LLRLLLR : check treeSlab2LLRLLLR ⟨500000000,750000000,250000000,375000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLRL,validSlab2LLRLLLRR⟩

def treeSlab2LLRLLL : Tree := .branch .a treeSlab2LLRLLLL treeSlab2LLRLLLR
theorem validSlab2LLRLLL : check treeSlab2LLRLLL ⟨500000000,750000000,250000000,375000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLLL,validSlab2LLRLLLR⟩

def treeSlab2LLRLLRRR : Tree := .branch .b treeSlab2LLRLLRRRL treeSlab2LLRLLRRRR
theorem validSlab2LLRLLRRR : check treeSlab2LLRLLRRR ⟨500000000,750000000,375000000,500000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRRL,validSlab2LLRLLRRRR⟩

def treeSlab2LLRLLRR : Tree := .branch .j treeSlab2LLRLLRRL treeSlab2LLRLLRRR
theorem validSlab2LLRLLRR : check treeSlab2LLRLLRR ⟨500000000,750000000,375000000,500000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRRL,validSlab2LLRLLRRR⟩

def treeSlab2LLRLLR : Tree := .branch .a treeSlab2LLRLLRL treeSlab2LLRLLRR
theorem validSlab2LLRLLR : check treeSlab2LLRLLR ⟨500000000,750000000,375000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLRL,validSlab2LLRLLRR⟩

def treeSlab2LLRLL : Tree := .branch .h treeSlab2LLRLLL treeSlab2LLRLLR
theorem validSlab2LLRLL : check treeSlab2LLRLL ⟨500000000,750000000,250000000,500000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLLL,validSlab2LLRLLR⟩

def treeSlab2LLRL : Tree := .branch .b treeSlab2LLRLL treeSlab2LLRLR
theorem validSlab2LLRL : check treeSlab2LLRL ⟨500000000,1000000000,250000000,500000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRLL,validSlab2LLRLR⟩

def treeSlab2LLRRLLLLL : Tree := .branch .b treeSlab2LLRRLLLLLL treeSlab2LLRRLLLLLR
theorem validSlab2LLRRLLLLL : check treeSlab2LLRRLLLLL ⟨500000000,750000000,250000000,375000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLLL,validSlab2LLRRLLLLLR⟩

def treeSlab2LLRRLLLLRR : Tree := .branch .h treeSlab2LLRRLLLLRRL treeSlab2LLRRLLLLRRR
theorem validSlab2LLRRLLLLRR : check treeSlab2LLRRLLLLRR ⟨625000000,750000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRRL,validSlab2LLRRLLLLRRR⟩

def treeSlab2LLRRLLLLR : Tree := .branch .b treeSlab2LLRRLLLLRL treeSlab2LLRRLLLLRR
theorem validSlab2LLRRLLLLR : check treeSlab2LLRRLLLLR ⟨500000000,750000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLRL,validSlab2LLRRLLLLRR⟩

def treeSlab2LLRRLLLL : Tree := .branch .j treeSlab2LLRRLLLLL treeSlab2LLRRLLLLR
theorem validSlab2LLRRLLLL : check treeSlab2LLRRLLLL ⟨500000000,750000000,250000000,375000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLLL,validSlab2LLRRLLLLR⟩

def treeSlab2LLRRLLLRL : Tree := .branch .b treeSlab2LLRRLLLRLL treeSlab2LLRRLLLRLR
theorem validSlab2LLRRLLLRL : check treeSlab2LLRRLLLRL ⟨500000000,750000000,250000000,375000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRLL,validSlab2LLRRLLLRLR⟩

def treeSlab2LLRRLLLRR : Tree := .branch .b treeSlab2LLRRLLLRRL treeSlab2LLRRLLLRRR
theorem validSlab2LLRRLLLRR : check treeSlab2LLRRLLLRR ⟨500000000,750000000,250000000,375000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRRL,validSlab2LLRRLLLRRR⟩

def treeSlab2LLRRLLLR : Tree := .branch .j treeSlab2LLRRLLLRL treeSlab2LLRRLLLRR
theorem validSlab2LLRRLLLR : check treeSlab2LLRRLLLR ⟨500000000,750000000,250000000,375000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLRL,validSlab2LLRRLLLRR⟩

def treeSlab2LLRRLLL : Tree := .branch .a treeSlab2LLRRLLLL treeSlab2LLRRLLLR
theorem validSlab2LLRRLLL : check treeSlab2LLRRLLL ⟨500000000,750000000,250000000,375000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLLL,validSlab2LLRRLLLR⟩

def treeSlab2LLRRLLRLLL : Tree := .branch .h treeSlab2LLRRLLRLLLL treeSlab2LLRRLLRLLLR
theorem validSlab2LLRRLLRLLL : check treeSlab2LLRRLLRLLL ⟨500000000,625000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLLLL,validSlab2LLRRLLRLLLR⟩

def treeSlab2LLRRLLRLL : Tree := .branch .b treeSlab2LLRRLLRLLL treeSlab2LLRRLLRLLR
theorem validSlab2LLRRLLRLL : check treeSlab2LLRRLLRLL ⟨500000000,750000000,375000000,500000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLLL,validSlab2LLRRLLRLLR⟩

def treeSlab2LLRRLLRLRLR : Tree := .branch .a treeSlab2LLRRLLRLRLRL treeSlab2LLRRLLRLRLRR
theorem validSlab2LLRRLLRLRLR : check treeSlab2LLRRLLRLRLR ⟨500000000,625000000,437500000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLRL,validSlab2LLRRLLRLRLRR⟩

def treeSlab2LLRRLLRLRL : Tree := .branch .h treeSlab2LLRRLLRLRLL treeSlab2LLRRLLRLRLR
theorem validSlab2LLRRLLRLRL : check treeSlab2LLRRLLRLRL ⟨500000000,625000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRLL,validSlab2LLRRLLRLRLR⟩

def treeSlab2LLRRLLRLRRL : Tree := .branch .a treeSlab2LLRRLLRLRRLL treeSlab2LLRRLLRLRRLR
theorem validSlab2LLRRLLRLRRL : check treeSlab2LLRRLLRLRRL ⟨625000000,750000000,375000000,437500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRLL,validSlab2LLRRLLRLRRLR⟩

def treeSlab2LLRRLLRLRRR : Tree := .branch .a treeSlab2LLRRLLRLRRRL treeSlab2LLRRLLRLRRRR
theorem validSlab2LLRRLLRLRRR : check treeSlab2LLRRLLRLRRR ⟨625000000,750000000,437500000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRRL,validSlab2LLRRLLRLRRRR⟩

def treeSlab2LLRRLLRLRR : Tree := .branch .h treeSlab2LLRRLLRLRRL treeSlab2LLRRLLRLRRR
theorem validSlab2LLRRLLRLRR : check treeSlab2LLRRLLRLRR ⟨625000000,750000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRRL,validSlab2LLRRLLRLRRR⟩

def treeSlab2LLRRLLRLR : Tree := .branch .b treeSlab2LLRRLLRLRL treeSlab2LLRRLLRLRR
theorem validSlab2LLRRLLRLR : check treeSlab2LLRRLLRLR ⟨500000000,750000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLRL,validSlab2LLRRLLRLRR⟩

def treeSlab2LLRRLLRL : Tree := .branch .j treeSlab2LLRRLLRLL treeSlab2LLRRLLRLR
theorem validSlab2LLRRLLRL : check treeSlab2LLRRLLRL ⟨500000000,750000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRLL,validSlab2LLRRLLRLR⟩

def treeSlab2LLRRLLRRLL : Tree := .branch .h treeSlab2LLRRLLRRLLL treeSlab2LLRRLLRRLLR
theorem validSlab2LLRRLLRRLL : check treeSlab2LLRRLLRRLL ⟨500000000,625000000,375000000,500000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRLLL,validSlab2LLRRLLRRLLR⟩

def treeSlab2LLRRLLRRL : Tree := .branch .b treeSlab2LLRRLLRRLL treeSlab2LLRRLLRRLR
theorem validSlab2LLRRLLRRL : check treeSlab2LLRRLLRRL ⟨500000000,750000000,375000000,500000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRLL,validSlab2LLRRLLRRLR⟩

def treeSlab2LLRRLLRRRL : Tree := .branch .h treeSlab2LLRRLLRRRLL treeSlab2LLRRLLRRRLR
theorem validSlab2LLRRLLRRRL : check treeSlab2LLRRLLRRRL ⟨500000000,625000000,375000000,500000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLLRRRLL,validSlab2LLRRLLRRRLR⟩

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

def treeSlab2LLRRLRLLR : Tree := .branch .b treeSlab2LLRRLRLLRL treeSlab2LLRRLRLLRR
theorem validSlab2LLRRLRLLR : check treeSlab2LLRRLRLLR ⟨750000000,1000000000,250000000,375000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLRL,validSlab2LLRRLRLLRR⟩

def treeSlab2LLRRLRLL : Tree := .branch .j treeSlab2LLRRLRLLL treeSlab2LLRRLRLLR
theorem validSlab2LLRRLRLL : check treeSlab2LLRRLRLL ⟨750000000,1000000000,250000000,375000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLLL,validSlab2LLRRLRLLR⟩

def treeSlab2LLRRLRLR : Tree := .branch .j treeSlab2LLRRLRLRL treeSlab2LLRRLRLRR
theorem validSlab2LLRRLRLR : check treeSlab2LLRRLRLR ⟨750000000,1000000000,250000000,375000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLRL,validSlab2LLRRLRLRR⟩

def treeSlab2LLRRLRL : Tree := .branch .a treeSlab2LLRRLRLL treeSlab2LLRRLRLR
theorem validSlab2LLRRLRL : check treeSlab2LLRRLRL ⟨750000000,1000000000,250000000,375000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRLL,validSlab2LLRRLRLR⟩

def treeSlab2LLRRLRRLRL : Tree := .branch .h treeSlab2LLRRLRRLRLL treeSlab2LLRRLRRLRLR
theorem validSlab2LLRRLRRLRL : check treeSlab2LLRRLRRLRL ⟨750000000,875000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLRLL,validSlab2LLRRLRRLRLR⟩

def treeSlab2LLRRLRRLR : Tree := .branch .b treeSlab2LLRRLRRLRL treeSlab2LLRRLRRLRR
theorem validSlab2LLRRLRRLR : check treeSlab2LLRRLRRLR ⟨750000000,1000000000,375000000,500000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLRL,validSlab2LLRRLRRLRR⟩

def treeSlab2LLRRLRRL : Tree := .branch .j treeSlab2LLRRLRRLL treeSlab2LLRRLRRLR
theorem validSlab2LLRRLRRL : check treeSlab2LLRRLRRL ⟨750000000,1000000000,375000000,500000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRLL,validSlab2LLRRLRRLR⟩

def treeSlab2LLRRLRRR : Tree := .branch .j treeSlab2LLRRLRRRL treeSlab2LLRRLRRRR
theorem validSlab2LLRRLRRR : check treeSlab2LLRRLRRR ⟨750000000,1000000000,375000000,500000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRRL,validSlab2LLRRLRRRR⟩

def treeSlab2LLRRLRR : Tree := .branch .a treeSlab2LLRRLRRL treeSlab2LLRRLRRR
theorem validSlab2LLRRLRR : check treeSlab2LLRRLRR ⟨750000000,1000000000,375000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRRL,validSlab2LLRRLRRR⟩

def treeSlab2LLRRLR : Tree := .branch .h treeSlab2LLRRLRL treeSlab2LLRRLRR
theorem validSlab2LLRRLR : check treeSlab2LLRRLR ⟨750000000,1000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLRL,validSlab2LLRRLRR⟩

def treeSlab2LLRRL : Tree := .branch .b treeSlab2LLRRLL treeSlab2LLRRLR
theorem validSlab2LLRRL : check treeSlab2LLRRL ⟨500000000,1000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRLL,validSlab2LLRRLR⟩

def treeSlab2LLRRRRL : Tree := .branch .a treeSlab2LLRRRRLL treeSlab2LLRRRRLR
theorem validSlab2LLRRRRL : check treeSlab2LLRRRRL ⟨750000000,1000000000,250000000,375000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LLRRRRLL,validSlab2LLRRRRLR⟩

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

def treeSlab2LRLLL : Tree := .branch .b treeSlab2LRLLLL treeSlab2LRLLLR
theorem validSlab2LRLLL : check treeSlab2LRLLL ⟨500000000,1000000000,0,250000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLLLL,validSlab2LRLLLR⟩

def treeSlab2LRLL : Tree := .branch .j treeSlab2LRLLL treeSlab2LRLLR
theorem validSlab2LRLL : check treeSlab2LRLL ⟨500000000,1000000000,0,250000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLLL,validSlab2LRLLR⟩

def treeSlab2LRL : Tree := .branch .a treeSlab2LRLL treeSlab2LRLR
theorem validSlab2LRL : check treeSlab2LRL ⟨500000000,1000000000,0,250000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRLL,validSlab2LRLR⟩

def treeSlab2LRRLLL : Tree := .branch .h treeSlab2LRRLLLL treeSlab2LRRLLLR
theorem validSlab2LRRLLL : check treeSlab2LRRLLL ⟨500000000,750000000,250000000,500000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2LRRLLLL,validSlab2LRRLLLR⟩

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

def treeSlab2RLLLLLRRL : Tree := .branch .h treeSlab2RLLLLLRRLL treeSlab2RLLLLLRRLR
theorem validSlab2RLLLLLRRL : check treeSlab2RLLLLLRRL ⟨500000000,625000000,500000000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRLL,validSlab2RLLLLLRRLR⟩

def treeSlab2RLLLLLRRR : Tree := .branch .h treeSlab2RLLLLLRRRL treeSlab2RLLLLLRRRR
theorem validSlab2RLLLLLRRR : check treeSlab2RLLLLLRRR ⟨625000000,750000000,500000000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRRL,validSlab2RLLLLLRRRR⟩

def treeSlab2RLLLLLRR : Tree := .branch .b treeSlab2RLLLLLRRL treeSlab2RLLLLLRRR
theorem validSlab2RLLLLLRR : check treeSlab2RLLLLLRR ⟨500000000,750000000,500000000,625000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRRL,validSlab2RLLLLLRRR⟩

def treeSlab2RLLLLLR : Tree := .branch .j treeSlab2RLLLLLRL treeSlab2RLLLLLRR
theorem validSlab2RLLLLLR : check treeSlab2RLLLLLR ⟨500000000,750000000,500000000,625000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLRL,validSlab2RLLLLLRR⟩

def treeSlab2RLLLLL : Tree := .branch .a treeSlab2RLLLLLL treeSlab2RLLLLLR
theorem validSlab2RLLLLL : check treeSlab2RLLLLL ⟨500000000,750000000,500000000,625000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLLL,validSlab2RLLLLLR⟩

def treeSlab2RLLLLRRRL : Tree := .branch .h treeSlab2RLLLLRRRLL treeSlab2RLLLLRRRLR
theorem validSlab2RLLLLRRRL : check treeSlab2RLLLLRRRL ⟨500000000,625000000,625000000,750000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLLRRRLL,validSlab2RLLLLRRRLR⟩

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

def treeSlab2RLLL : Tree := .branch .b treeSlab2RLLLL treeSlab2RLLLR
theorem validSlab2RLLL : check treeSlab2RLLL ⟨500000000,1000000000,500000000,750000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLLL,validSlab2RLLLR⟩

def treeSlab2RLLRLLLLL : Tree := .branch .b treeSlab2RLLRLLLLLL treeSlab2RLLRLLLLLR
theorem validSlab2RLLRLLLLL : check treeSlab2RLLRLLLLL ⟨500000000,750000000,500000000,625000000,250000000,375000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLLL,validSlab2RLLRLLLLLR⟩

def treeSlab2RLLRLLLLRLL : Tree := .branch .a treeSlab2RLLRLLLLRLLL treeSlab2RLLRLLLLRLLR
theorem validSlab2RLLRLLLLRLL : check treeSlab2RLLRLLLLRLL ⟨500000000,625000000,500000000,562500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLLL,validSlab2RLLRLLLLRLLR⟩

def treeSlab2RLLRLLLLRLRL : Tree := .branch .j treeSlab2RLLRLLLLRLRLL treeSlab2RLLRLLLLRLRLR
theorem validSlab2RLLRLLLLRLRL : check treeSlab2RLLRLLLLRLRL ⟨500000000,625000000,562500000,625000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRLL,validSlab2RLLRLLLLRLRLR⟩

def treeSlab2RLLRLLLLRLRR : Tree := .branch .j treeSlab2RLLRLLLLRLRRL treeSlab2RLLRLLLLRLRRR
theorem validSlab2RLLRLLLLRLRR : check treeSlab2RLLRLLLLRLRR ⟨500000000,625000000,562500000,625000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRRL,validSlab2RLLRLLLLRLRRR⟩

def treeSlab2RLLRLLLLRLR : Tree := .branch .a treeSlab2RLLRLLLLRLRL treeSlab2RLLRLLLLRLRR
theorem validSlab2RLLRLLLLRLR : check treeSlab2RLLRLLLLRLR ⟨500000000,625000000,562500000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLRL,validSlab2RLLRLLLLRLRR⟩

def treeSlab2RLLRLLLLRL : Tree := .branch .h treeSlab2RLLRLLLLRLL treeSlab2RLLRLLLLRLR
theorem validSlab2RLLRLLLLRL : check treeSlab2RLLRLLLLRL ⟨500000000,625000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRLL,validSlab2RLLRLLLLRLR⟩

def treeSlab2RLLRLLLLRRL : Tree := .branch .a treeSlab2RLLRLLLLRRLL treeSlab2RLLRLLLLRRLR
theorem validSlab2RLLRLLLLRRL : check treeSlab2RLLRLLLLRRL ⟨625000000,750000000,500000000,562500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRLL,validSlab2RLLRLLLLRRLR⟩

def treeSlab2RLLRLLLLRRR : Tree := .branch .a treeSlab2RLLRLLLLRRRL treeSlab2RLLRLLLLRRRR
theorem validSlab2RLLRLLLLRRR : check treeSlab2RLLRLLLLRRR ⟨625000000,750000000,562500000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRRL,validSlab2RLLRLLLLRRRR⟩

def treeSlab2RLLRLLLLRR : Tree := .branch .h treeSlab2RLLRLLLLRRL treeSlab2RLLRLLLLRRR
theorem validSlab2RLLRLLLLRR : check treeSlab2RLLRLLLLRR ⟨625000000,750000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRRL,validSlab2RLLRLLLLRRR⟩

def treeSlab2RLLRLLLLR : Tree := .branch .b treeSlab2RLLRLLLLRL treeSlab2RLLRLLLLRR
theorem validSlab2RLLRLLLLR : check treeSlab2RLLRLLLLR ⟨500000000,750000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLRL,validSlab2RLLRLLLLRR⟩

def treeSlab2RLLRLLLL : Tree := .branch .j treeSlab2RLLRLLLLL treeSlab2RLLRLLLLR
theorem validSlab2RLLRLLLL : check treeSlab2RLLRLLLL ⟨500000000,750000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLLL,validSlab2RLLRLLLLR⟩

def treeSlab2RLLRLLLRL : Tree := .branch .b treeSlab2RLLRLLLRLL treeSlab2RLLRLLLRLR
theorem validSlab2RLLRLLLRL : check treeSlab2RLLRLLLRL ⟨500000000,750000000,500000000,625000000,375000000,500000000,0,125000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRLL,validSlab2RLLRLLLRLR⟩

def treeSlab2RLLRLLLRRLL : Tree := .branch .a treeSlab2RLLRLLLRRLLL treeSlab2RLLRLLLRRLLR
theorem validSlab2RLLRLLLRRLL : check treeSlab2RLLRLLLRRLL ⟨500000000,625000000,500000000,562500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLLL,validSlab2RLLRLLLRRLLR⟩

def treeSlab2RLLRLLLRRLR : Tree := .branch .a treeSlab2RLLRLLLRRLRL treeSlab2RLLRLLLRRLRR
theorem validSlab2RLLRLLLRRLR : check treeSlab2RLLRLLLRRLR ⟨500000000,625000000,562500000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLRL,validSlab2RLLRLLLRRLRR⟩

def treeSlab2RLLRLLLRRL : Tree := .branch .h treeSlab2RLLRLLLRRLL treeSlab2RLLRLLLRRLR
theorem validSlab2RLLRLLLRRL : check treeSlab2RLLRLLLRRL ⟨500000000,625000000,500000000,625000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLLRRLL,validSlab2RLLRLLLRRLR⟩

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

def treeSlab2RLLRLLRLRLLL : Tree := .branch .j treeSlab2RLLRLLRLRLLLL treeSlab2RLLRLLRLRLLLR
theorem validSlab2RLLRLLRLRLLL : check treeSlab2RLLRLLRLRLLL ⟨500000000,625000000,625000000,687500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLLL,validSlab2RLLRLLRLRLLLR⟩

def treeSlab2RLLRLLRLRLLR : Tree := .branch .j treeSlab2RLLRLLRLRLLRL treeSlab2RLLRLLRLRLLRR
theorem validSlab2RLLRLLRLRLLR : check treeSlab2RLLRLLRLRLLR ⟨500000000,625000000,625000000,687500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLRL,validSlab2RLLRLLRLRLLRR⟩

def treeSlab2RLLRLLRLRLL : Tree := .branch .a treeSlab2RLLRLLRLRLLL treeSlab2RLLRLLRLRLLR
theorem validSlab2RLLRLLRLRLL : check treeSlab2RLLRLLRLRLL ⟨500000000,625000000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLLL,validSlab2RLLRLLRLRLLR⟩

def treeSlab2RLLRLLRLRLRL : Tree := .branch .j treeSlab2RLLRLLRLRLRLL treeSlab2RLLRLLRLRLRLR
theorem validSlab2RLLRLLRLRLRL : check treeSlab2RLLRLLRLRLRL ⟨500000000,625000000,687500000,750000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRLL,validSlab2RLLRLLRLRLRLR⟩

def treeSlab2RLLRLLRLRLRR : Tree := .branch .j treeSlab2RLLRLLRLRLRRL treeSlab2RLLRLLRLRLRRR
theorem validSlab2RLLRLLRLRLRR : check treeSlab2RLLRLLRLRLRR ⟨500000000,625000000,687500000,750000000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRRL,validSlab2RLLRLLRLRLRRR⟩

def treeSlab2RLLRLLRLRLR : Tree := .branch .a treeSlab2RLLRLLRLRLRL treeSlab2RLLRLLRLRLRR
theorem validSlab2RLLRLLRLRLR : check treeSlab2RLLRLLRLRLR ⟨500000000,625000000,687500000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLRL,validSlab2RLLRLLRLRLRR⟩

def treeSlab2RLLRLLRLRL : Tree := .branch .h treeSlab2RLLRLLRLRLL treeSlab2RLLRLLRLRLR
theorem validSlab2RLLRLLRLRL : check treeSlab2RLLRLLRLRL ⟨500000000,625000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRLL,validSlab2RLLRLLRLRLR⟩

def treeSlab2RLLRLLRLRRLL : Tree := .branch .j treeSlab2RLLRLLRLRRLLL treeSlab2RLLRLLRLRRLLR
theorem validSlab2RLLRLLRLRRLL : check treeSlab2RLLRLLRLRRLL ⟨625000000,750000000,625000000,687500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLLL,validSlab2RLLRLLRLRRLLR⟩

def treeSlab2RLLRLLRLRRLR : Tree := .branch .j treeSlab2RLLRLLRLRRLRL treeSlab2RLLRLLRLRRLRR
theorem validSlab2RLLRLLRLRRLR : check treeSlab2RLLRLLRLRRLR ⟨625000000,750000000,625000000,687500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLRL,validSlab2RLLRLLRLRRLRR⟩

def treeSlab2RLLRLLRLRRL : Tree := .branch .a treeSlab2RLLRLLRLRRLL treeSlab2RLLRLLRLRRLR
theorem validSlab2RLLRLLRLRRL : check treeSlab2RLLRLLRLRRL ⟨625000000,750000000,625000000,687500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRLL,validSlab2RLLRLLRLRRLR⟩

def treeSlab2RLLRLLRLRRRL : Tree := .branch .j treeSlab2RLLRLLRLRRRLL treeSlab2RLLRLLRLRRRLR
theorem validSlab2RLLRLLRLRRRL : check treeSlab2RLLRLLRLRRRL ⟨625000000,750000000,687500000,750000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRLRRRLL,validSlab2RLLRLLRLRRRLR⟩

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

def treeSlab2RLLRLLRRRLLL : Tree := .branch .j treeSlab2RLLRLLRRRLLLL treeSlab2RLLRLLRRRLLLR
theorem validSlab2RLLRLLRRRLLL : check treeSlab2RLLRLLRRRLLL ⟨500000000,625000000,625000000,687500000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLLL,validSlab2RLLRLLRRRLLLR⟩

def treeSlab2RLLRLLRRRLL : Tree := .branch .a treeSlab2RLLRLLRRRLLL treeSlab2RLLRLLRRRLLR
theorem validSlab2RLLRLLRRRLL : check treeSlab2RLLRLLRRRLL ⟨500000000,625000000,625000000,687500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLLL,validSlab2RLLRLLRRRLLR⟩

def treeSlab2RLLRLLRRRLRL : Tree := .branch .j treeSlab2RLLRLLRRRLRLL treeSlab2RLLRLLRRRLRLR
theorem validSlab2RLLRLLRRRLRL : check treeSlab2RLLRLLRRRLRL ⟨500000000,625000000,687500000,750000000,375000000,437500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRLL,validSlab2RLLRLLRRRLRLR⟩

def treeSlab2RLLRLLRRRLR : Tree := .branch .a treeSlab2RLLRLLRRRLRL treeSlab2RLLRLLRRRLRR
theorem validSlab2RLLRLLRRRLR : check treeSlab2RLLRLLRRRLR ⟨500000000,625000000,687500000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLRL,validSlab2RLLRLLRRRLRR⟩

def treeSlab2RLLRLLRRRL : Tree := .branch .h treeSlab2RLLRLLRRRLL treeSlab2RLLRLLRRRLR
theorem validSlab2RLLRLLRRRL : check treeSlab2RLLRLLRRRL ⟨500000000,625000000,625000000,750000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRLL,validSlab2RLLRLLRRRLR⟩

def treeSlab2RLLRLLRRRRL : Tree := .branch .a treeSlab2RLLRLLRRRRLL treeSlab2RLLRLLRRRRLR
theorem validSlab2RLLRLLRRRRL : check treeSlab2RLLRLLRRRRL ⟨625000000,750000000,625000000,687500000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLLRRRRLL,validSlab2RLLRLLRRRRLR⟩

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

def treeSlab2RLLRLRLLRL : Tree := .branch .h treeSlab2RLLRLRLLRLL treeSlab2RLLRLRLLRLR
theorem validSlab2RLLRLRLLRL : check treeSlab2RLLRLRLLRL ⟨750000000,875000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLRLL,validSlab2RLLRLRLLRLR⟩

def treeSlab2RLLRLRLLR : Tree := .branch .b treeSlab2RLLRLRLLRL treeSlab2RLLRLRLLRR
theorem validSlab2RLLRLRLLR : check treeSlab2RLLRLRLLR ⟨750000000,1000000000,500000000,625000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLRL,validSlab2RLLRLRLLRR⟩

def treeSlab2RLLRLRLL : Tree := .branch .j treeSlab2RLLRLRLLL treeSlab2RLLRLRLLR
theorem validSlab2RLLRLRLL : check treeSlab2RLLRLRLL ⟨750000000,1000000000,500000000,625000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLLL,validSlab2RLLRLRLLR⟩

def treeSlab2RLLRLRLR : Tree := .branch .j treeSlab2RLLRLRLRL treeSlab2RLLRLRLRR
theorem validSlab2RLLRLRLR : check treeSlab2RLLRLRLR ⟨750000000,1000000000,500000000,625000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLRL,validSlab2RLLRLRLRR⟩

def treeSlab2RLLRLRL : Tree := .branch .a treeSlab2RLLRLRLL treeSlab2RLLRLRLR
theorem validSlab2RLLRLRL : check treeSlab2RLLRLRL ⟨750000000,1000000000,500000000,625000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRLL,validSlab2RLLRLRLR⟩

def treeSlab2RLLRLRRLRL : Tree := .branch .h treeSlab2RLLRLRRLRLL treeSlab2RLLRLRRLRLR
theorem validSlab2RLLRLRRLRL : check treeSlab2RLLRLRRLRL ⟨750000000,875000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLRLL,validSlab2RLLRLRRLRLR⟩

def treeSlab2RLLRLRRLR : Tree := .branch .b treeSlab2RLLRLRRLRL treeSlab2RLLRLRRLRR
theorem validSlab2RLLRLRRLR : check treeSlab2RLLRLRRLR ⟨750000000,1000000000,625000000,750000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLRL,validSlab2RLLRLRRLRR⟩

def treeSlab2RLLRLRRL : Tree := .branch .j treeSlab2RLLRLRRLL treeSlab2RLLRLRRLR
theorem validSlab2RLLRLRRL : check treeSlab2RLLRLRRL ⟨750000000,1000000000,625000000,750000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRLRRLL,validSlab2RLLRLRRLR⟩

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

def treeSlab2RLLRRLL : Tree := .branch .a treeSlab2RLLRRLLL treeSlab2RLLRRLLR
theorem validSlab2RLLRRLL : check treeSlab2RLLRRLL ⟨500000000,750000000,500000000,625000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLLL,validSlab2RLLRRLLR⟩

def treeSlab2RLLRRLRLR : Tree := .branch .h treeSlab2RLLRRLRLRL treeSlab2RLLRRLRLRR
theorem validSlab2RLLRRLRLR : check treeSlab2RLLRRLRLR ⟨625000000,750000000,625000000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLRL,validSlab2RLLRRLRLRR⟩

def treeSlab2RLLRRLRL : Tree := .branch .b treeSlab2RLLRRLRLL treeSlab2RLLRRLRLR
theorem validSlab2RLLRRLRL : check treeSlab2RLLRRLRL ⟨500000000,750000000,625000000,750000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRLL,validSlab2RLLRRLRLR⟩

def treeSlab2RLLRRLR : Tree := .branch .a treeSlab2RLLRRLRL treeSlab2RLLRRLRR
theorem validSlab2RLLRRLR : check treeSlab2RLLRRLR ⟨500000000,750000000,625000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLRL,validSlab2RLLRRLRR⟩

def treeSlab2RLLRRL : Tree := .branch .h treeSlab2RLLRRLL treeSlab2RLLRRLR
theorem validSlab2RLLRRL : check treeSlab2RLLRRL ⟨500000000,750000000,500000000,750000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRLL,validSlab2RLLRRLR⟩

def treeSlab2RLLRRRLLL : Tree := .branch .h treeSlab2RLLRRRLLLL treeSlab2RLLRRRLLLR
theorem validSlab2RLLRRRLLL : check treeSlab2RLLRRRLLL ⟨750000000,875000000,500000000,625000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLLL,validSlab2RLLRRRLLLR⟩

def treeSlab2RLLRRRLL : Tree := .branch .b treeSlab2RLLRRRLLL treeSlab2RLLRRRLLR
theorem validSlab2RLLRRRLL : check treeSlab2RLLRRRLL ⟨750000000,1000000000,500000000,625000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLLL,validSlab2RLLRRRLLR⟩

def treeSlab2RLLRRRLRL : Tree := .branch .b treeSlab2RLLRRRLRLL treeSlab2RLLRRRLRLR
theorem validSlab2RLLRRRLRL : check treeSlab2RLLRRRLRL ⟨750000000,1000000000,500000000,625000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLRLL,validSlab2RLLRRRLRLR⟩

def treeSlab2RLLRRRLR : Tree := .branch .j treeSlab2RLLRRRLRL treeSlab2RLLRRRLRR
theorem validSlab2RLLRRRLR : check treeSlab2RLLRRRLR ⟨750000000,1000000000,500000000,625000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLRL,validSlab2RLLRRRLRR⟩

def treeSlab2RLLRRRL : Tree := .branch .a treeSlab2RLLRRRLL treeSlab2RLLRRRLR
theorem validSlab2RLLRRRL : check treeSlab2RLLRRRL ⟨750000000,1000000000,500000000,625000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRLL,validSlab2RLLRRRLR⟩

def treeSlab2RLLRRRRLL : Tree := .branch .h treeSlab2RLLRRRRLLL treeSlab2RLLRRRRLLR
theorem validSlab2RLLRRRRLL : check treeSlab2RLLRRRRLL ⟨750000000,875000000,625000000,750000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLLL,validSlab2RLLRRRRLLR⟩

def treeSlab2RLLRRRRL : Tree := .branch .b treeSlab2RLLRRRRLL treeSlab2RLLRRRRLR
theorem validSlab2RLLRRRRL : check treeSlab2RLLRRRRL ⟨750000000,1000000000,625000000,750000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLLRRRRLL,validSlab2RLLRRRRLR⟩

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

def treeSlab2RLRLLLRRLLR : Tree := .branch .j treeSlab2RLRLLLRRLLRL treeSlab2RLRLLLRRLLRR
theorem validSlab2RLRLLLRRLLR : check treeSlab2RLRLLLRRLLR ⟨500000000,625000000,750000000,812500000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLRL,validSlab2RLRLLLRRLLRR⟩

def treeSlab2RLRLLLRRLL : Tree := .branch .a treeSlab2RLRLLLRRLLL treeSlab2RLRLLLRRLLR
theorem validSlab2RLRLLLRRLL : check treeSlab2RLRLLLRRLL ⟨500000000,625000000,750000000,812500000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLLL,validSlab2RLRLLLRRLLR⟩

def treeSlab2RLRLLLRRLRR : Tree := .branch .j treeSlab2RLRLLLRRLRRL treeSlab2RLRLLLRRLRRR
theorem validSlab2RLRLLLRRLRR : check treeSlab2RLRLLLRRLRR ⟨500000000,625000000,812500000,875000000,187500000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRRL,validSlab2RLRLLLRRLRRR⟩

def treeSlab2RLRLLLRRLR : Tree := .branch .a treeSlab2RLRLLLRRLRL treeSlab2RLRLLLRRLRR
theorem validSlab2RLRLLLRRLR : check treeSlab2RLRLLLRRLR ⟨500000000,625000000,812500000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLRL,validSlab2RLRLLLRRLRR⟩

def treeSlab2RLRLLLRRL : Tree := .branch .h treeSlab2RLRLLLRRLL treeSlab2RLRLLLRRLR
theorem validSlab2RLRLLLRRL : check treeSlab2RLRLLLRRL ⟨500000000,625000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRLL,validSlab2RLRLLLRRLR⟩

def treeSlab2RLRLLLRRR : Tree := .branch .h treeSlab2RLRLLLRRRL treeSlab2RLRLLLRRRR
theorem validSlab2RLRLLLRRR : check treeSlab2RLRLLLRRR ⟨625000000,750000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRRL,validSlab2RLRLLLRRRR⟩

def treeSlab2RLRLLLRR : Tree := .branch .b treeSlab2RLRLLLRRL treeSlab2RLRLLLRRR
theorem validSlab2RLRLLLRR : check treeSlab2RLRLLLRR ⟨500000000,750000000,750000000,875000000,125000000,250000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRRL,validSlab2RLRLLLRRR⟩

def treeSlab2RLRLLLR : Tree := .branch .j treeSlab2RLRLLLRL treeSlab2RLRLLLRR
theorem validSlab2RLRLLLR : check treeSlab2RLRLLLR ⟨500000000,750000000,750000000,875000000,125000000,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLRL,validSlab2RLRLLLRR⟩

def treeSlab2RLRLLL : Tree := .branch .a treeSlab2RLRLLLL treeSlab2RLRLLLR
theorem validSlab2RLRLLL : check treeSlab2RLRLLL ⟨500000000,750000000,750000000,875000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLLLL,validSlab2RLRLLLR⟩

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

def treeSlab2RLRL : Tree := .branch .b treeSlab2RLRLL treeSlab2RLRLR
theorem validSlab2RLRL : check treeSlab2RLRL ⟨500000000,1000000000,750000000,1000000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRLL,validSlab2RLRLR⟩

def treeSlab2RLRRLLLLRLLLR : Tree := .branch .b treeSlab2RLRRLLLLRLLLRL treeSlab2RLRRLLLLRLLLRR
theorem validSlab2RLRRLLLLRLLLR : check treeSlab2RLRRLLLLRLLLR ⟨500000000,625000000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLRL,validSlab2RLRRLLLLRLLLRR⟩

def treeSlab2RLRRLLLLRLLL : Tree := .branch .j treeSlab2RLRRLLLLRLLLL treeSlab2RLRRLLLLRLLLR
theorem validSlab2RLRRLLLLRLLL : check treeSlab2RLRRLLLLRLLL ⟨500000000,625000000,750000000,812500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLLL,validSlab2RLRRLLLLRLLLR⟩

def treeSlab2RLRRLLLLRLLR : Tree := .branch .j treeSlab2RLRRLLLLRLLRL treeSlab2RLRRLLLLRLLRR
theorem validSlab2RLRRLLLLRLLR : check treeSlab2RLRRLLLLRLLR ⟨500000000,625000000,750000000,812500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLRL,validSlab2RLRRLLLLRLLRR⟩

def treeSlab2RLRRLLLLRLL : Tree := .branch .a treeSlab2RLRRLLLLRLLL treeSlab2RLRRLLLLRLLR
theorem validSlab2RLRRLLLLRLL : check treeSlab2RLRRLLLLRLL ⟨500000000,625000000,750000000,812500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLLL,validSlab2RLRRLLLLRLLR⟩

def treeSlab2RLRRLLLLRLRL : Tree := .branch .j treeSlab2RLRRLLLLRLRLL treeSlab2RLRRLLLLRLRLR
theorem validSlab2RLRRLLLLRLRL : check treeSlab2RLRRLLLLRLRL ⟨500000000,625000000,812500000,875000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRLL,validSlab2RLRRLLLLRLRLR⟩

def treeSlab2RLRRLLLLRLR : Tree := .branch .a treeSlab2RLRRLLLLRLRL treeSlab2RLRRLLLLRLRR
theorem validSlab2RLRRLLLLRLR : check treeSlab2RLRRLLLLRLR ⟨500000000,625000000,812500000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLRL,validSlab2RLRRLLLLRLRR⟩

def treeSlab2RLRRLLLLRL : Tree := .branch .h treeSlab2RLRRLLLLRLL treeSlab2RLRRLLLLRLR
theorem validSlab2RLRRLLLLRL : check treeSlab2RLRRLLLLRL ⟨500000000,625000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRLL,validSlab2RLRRLLLLRLR⟩

def treeSlab2RLRRLLLLRRLLR : Tree := .branch .b treeSlab2RLRRLLLLRRLLRL treeSlab2RLRRLLLLRRLLRR
theorem validSlab2RLRRLLLLRRLLR : check treeSlab2RLRRLLLLRRLLR ⟨625000000,750000000,750000000,812500000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLRL,validSlab2RLRRLLLLRRLLRR⟩

def treeSlab2RLRRLLLLRRLL : Tree := .branch .j treeSlab2RLRRLLLLRRLLL treeSlab2RLRRLLLLRRLLR
theorem validSlab2RLRRLLLLRRLL : check treeSlab2RLRRLLLLRRLL ⟨625000000,750000000,750000000,812500000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLLL,validSlab2RLRRLLLLRRLLR⟩

def treeSlab2RLRRLLLLRRLR : Tree := .branch .j treeSlab2RLRRLLLLRRLRL treeSlab2RLRRLLLLRRLRR
theorem validSlab2RLRRLLLLRRLR : check treeSlab2RLRRLLLLRRLR ⟨625000000,750000000,750000000,812500000,312500000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLRL,validSlab2RLRRLLLLRRLRR⟩

def treeSlab2RLRRLLLLRRL : Tree := .branch .a treeSlab2RLRRLLLLRRLL treeSlab2RLRRLLLLRRLR
theorem validSlab2RLRRLLLLRRL : check treeSlab2RLRRLLLLRRL ⟨625000000,750000000,750000000,812500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRLL,validSlab2RLRRLLLLRRLR⟩

def treeSlab2RLRRLLLLRRRLR : Tree := .branch .b treeSlab2RLRRLLLLRRRLRL treeSlab2RLRRLLLLRRRLRR
theorem validSlab2RLRRLLLLRRRLR : check treeSlab2RLRRLLLLRRRLR ⟨625000000,750000000,812500000,875000000,250000000,312500000,187500000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLRL,validSlab2RLRRLLLLRRRLRR⟩

def treeSlab2RLRRLLLLRRRL : Tree := .branch .j treeSlab2RLRRLLLLRRRLL treeSlab2RLRRLLLLRRRLR
theorem validSlab2RLRRLLLLRRRL : check treeSlab2RLRRLLLLRRRL ⟨625000000,750000000,812500000,875000000,250000000,312500000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRLL,validSlab2RLRRLLLLRRRLR⟩

def treeSlab2RLRRLLLLRRR : Tree := .branch .a treeSlab2RLRRLLLLRRRL treeSlab2RLRRLLLLRRRR
theorem validSlab2RLRRLLLLRRR : check treeSlab2RLRRLLLLRRR ⟨625000000,750000000,812500000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRRL,validSlab2RLRRLLLLRRRR⟩

def treeSlab2RLRRLLLLRR : Tree := .branch .h treeSlab2RLRRLLLLRRL treeSlab2RLRRLLLLRRR
theorem validSlab2RLRRLLLLRR : check treeSlab2RLRRLLLLRR ⟨625000000,750000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRRL,validSlab2RLRRLLLLRRR⟩

def treeSlab2RLRRLLLLR : Tree := .branch .b treeSlab2RLRRLLLLRL treeSlab2RLRRLLLLRR
theorem validSlab2RLRRLLLLR : check treeSlab2RLRRLLLLR ⟨500000000,750000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLRL,validSlab2RLRRLLLLRR⟩

def treeSlab2RLRRLLLL : Tree := .branch .j treeSlab2RLRRLLLLL treeSlab2RLRRLLLLR
theorem validSlab2RLRRLLLL : check treeSlab2RLRRLLLL ⟨500000000,750000000,750000000,875000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLLL,validSlab2RLRRLLLLR⟩

def treeSlab2RLRRLLLRRR : Tree := .branch .h treeSlab2RLRRLLLRRRL treeSlab2RLRRLLLRRRR
theorem validSlab2RLRRLLLRRR : check treeSlab2RLRRLLLRRR ⟨625000000,750000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRRL,validSlab2RLRRLLLRRRR⟩

def treeSlab2RLRRLLLRR : Tree := .branch .b treeSlab2RLRRLLLRRL treeSlab2RLRRLLLRRR
theorem validSlab2RLRRLLLRR : check treeSlab2RLRRLLLRR ⟨500000000,750000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRRL,validSlab2RLRRLLLRRR⟩

def treeSlab2RLRRLLLR : Tree := .branch .j treeSlab2RLRRLLLRL treeSlab2RLRRLLLRR
theorem validSlab2RLRRLLLR : check treeSlab2RLRRLLLR ⟨500000000,750000000,750000000,875000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLRL,validSlab2RLRRLLLRR⟩

def treeSlab2RLRRLLL : Tree := .branch .a treeSlab2RLRRLLLL treeSlab2RLRRLLLR
theorem validSlab2RLRRLLL : check treeSlab2RLRRLLL ⟨500000000,750000000,750000000,875000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLLL,validSlab2RLRRLLLR⟩

def treeSlab2RLRRLLRLRRL : Tree := .branch .a treeSlab2RLRRLLRLRRLL treeSlab2RLRRLLRLRRLR
theorem validSlab2RLRRLLRLRRL : check treeSlab2RLRRLLRLRRL ⟨625000000,750000000,875000000,937500000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLLRLRRLL,validSlab2RLRRLLRLRRLR⟩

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

def treeSlab2RLRRLRLLRL : Tree := .branch .h treeSlab2RLRRLRLLRLL treeSlab2RLRRLRLLRLR
theorem validSlab2RLRRLRLLRL : check treeSlab2RLRRLRLLRL ⟨750000000,875000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRLL,validSlab2RLRRLRLLRLR⟩

def treeSlab2RLRRLRLLR : Tree := .branch .b treeSlab2RLRRLRLLRL treeSlab2RLRRLRLLRR
theorem validSlab2RLRRLRLLR : check treeSlab2RLRRLRLLR ⟨750000000,1000000000,750000000,875000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLRL,validSlab2RLRRLRLLRR⟩

def treeSlab2RLRRLRLL : Tree := .branch .j treeSlab2RLRRLRLLL treeSlab2RLRRLRLLR
theorem validSlab2RLRRLRLL : check treeSlab2RLRRLRLL ⟨750000000,1000000000,750000000,875000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLLL,validSlab2RLRRLRLLR⟩

def treeSlab2RLRRLRLRR : Tree := .branch .b treeSlab2RLRRLRLRRL treeSlab2RLRRLRLRRR
theorem validSlab2RLRRLRLRR : check treeSlab2RLRRLRLRR ⟨750000000,1000000000,750000000,875000000,375000000,500000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLRRL,validSlab2RLRRLRLRRR⟩

def treeSlab2RLRRLRLR : Tree := .branch .j treeSlab2RLRRLRLRL treeSlab2RLRRLRLRR
theorem validSlab2RLRRLRLR : check treeSlab2RLRRLRLR ⟨750000000,1000000000,750000000,875000000,375000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLRL,validSlab2RLRRLRLRR⟩

def treeSlab2RLRRLRL : Tree := .branch .a treeSlab2RLRRLRLL treeSlab2RLRRLRLR
theorem validSlab2RLRRLRL : check treeSlab2RLRRLRL ⟨750000000,1000000000,750000000,875000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRLL,validSlab2RLRRLRLR⟩

def treeSlab2RLRRLRRLRL : Tree := .branch .h treeSlab2RLRRLRRLRLL treeSlab2RLRRLRRLRLR
theorem validSlab2RLRRLRRLRL : check treeSlab2RLRRLRRLRL ⟨750000000,875000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRLL,validSlab2RLRRLRRLRLR⟩

def treeSlab2RLRRLRRLR : Tree := .branch .b treeSlab2RLRRLRRLRL treeSlab2RLRRLRRLRR
theorem validSlab2RLRRLRRLR : check treeSlab2RLRRLRRLR ⟨750000000,1000000000,875000000,1000000000,250000000,375000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLRL,validSlab2RLRRLRRLRR⟩

def treeSlab2RLRRLRRL : Tree := .branch .j treeSlab2RLRRLRRLL treeSlab2RLRRLRRLR
theorem validSlab2RLRRLRRL : check treeSlab2RLRRLRRL ⟨750000000,1000000000,875000000,1000000000,250000000,375000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRLL,validSlab2RLRRLRRLR⟩

def treeSlab2RLRRLRR : Tree := .branch .a treeSlab2RLRRLRRL treeSlab2RLRRLRRR
theorem validSlab2RLRRLRR : check treeSlab2RLRRLRR ⟨750000000,1000000000,875000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRRL,validSlab2RLRRLRRR⟩

def treeSlab2RLRRLR : Tree := .branch .h treeSlab2RLRRLRL treeSlab2RLRRLRR
theorem validSlab2RLRRLR : check treeSlab2RLRRLR ⟨750000000,1000000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLRL,validSlab2RLRRLRR⟩

def treeSlab2RLRRL : Tree := .branch .b treeSlab2RLRRLL treeSlab2RLRRLR
theorem validSlab2RLRRL : check treeSlab2RLRRL ⟨500000000,1000000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRLL,validSlab2RLRRLR⟩

def treeSlab2RLRRRLLLRR : Tree := .branch .a treeSlab2RLRRRLLLRRL treeSlab2RLRRRLLLRRR
theorem validSlab2RLRRRLLLRR : check treeSlab2RLRRRLLLRR ⟨625000000,750000000,812500000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRRL,validSlab2RLRRRLLLRRR⟩

def treeSlab2RLRRRLLLR : Tree := .branch .h treeSlab2RLRRRLLLRL treeSlab2RLRRRLLLRR
theorem validSlab2RLRRRLLLR : check treeSlab2RLRRRLLLR ⟨625000000,750000000,750000000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLRL,validSlab2RLRRRLLLRR⟩

def treeSlab2RLRRRLLL : Tree := .branch .b treeSlab2RLRRRLLLL treeSlab2RLRRRLLLR
theorem validSlab2RLRRRLLL : check treeSlab2RLRRRLLL ⟨500000000,750000000,750000000,875000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLLL,validSlab2RLRRRLLLR⟩

def treeSlab2RLRRRLLRL : Tree := .branch .b treeSlab2RLRRRLLRLL treeSlab2RLRRRLLRLR
theorem validSlab2RLRRRLLRL : check treeSlab2RLRRRLLRL ⟨500000000,750000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLRLL,validSlab2RLRRRLLRLR⟩

def treeSlab2RLRRRLLR : Tree := .branch .j treeSlab2RLRRRLLRL treeSlab2RLRRRLLRR
theorem validSlab2RLRRRLLR : check treeSlab2RLRRRLLR ⟨500000000,750000000,750000000,875000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLRL,validSlab2RLRRRLLRR⟩

def treeSlab2RLRRRLL : Tree := .branch .a treeSlab2RLRRRLLL treeSlab2RLRRRLLR
theorem validSlab2RLRRRLL : check treeSlab2RLRRRLL ⟨500000000,750000000,750000000,875000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLLL,validSlab2RLRRRLLR⟩

def treeSlab2RLRRRLRL : Tree := .branch .b treeSlab2RLRRRLRLL treeSlab2RLRRRLRLR
theorem validSlab2RLRRRLRL : check treeSlab2RLRRRLRL ⟨500000000,750000000,875000000,1000000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRLL,validSlab2RLRRRLRLR⟩

def treeSlab2RLRRRLR : Tree := .branch .a treeSlab2RLRRRLRL treeSlab2RLRRRLRR
theorem validSlab2RLRRRLR : check treeSlab2RLRRRLR ⟨500000000,750000000,875000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLRL,validSlab2RLRRRLRR⟩

def treeSlab2RLRRRL : Tree := .branch .h treeSlab2RLRRRLL treeSlab2RLRRRLR
theorem validSlab2RLRRRL : check treeSlab2RLRRRL ⟨500000000,750000000,750000000,1000000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRLL,validSlab2RLRRRLR⟩

def treeSlab2RLRRRRLLLL : Tree := .branch .a treeSlab2RLRRRRLLLLL treeSlab2RLRRRRLLLLR
theorem validSlab2RLRRRRLLLL : check treeSlab2RLRRRRLLLL ⟨750000000,875000000,750000000,812500000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLLL,validSlab2RLRRRRLLLLR⟩

def treeSlab2RLRRRRLLLR : Tree := .branch .a treeSlab2RLRRRRLLLRL treeSlab2RLRRRRLLLRR
theorem validSlab2RLRRRRLLLR : check treeSlab2RLRRRRLLLR ⟨750000000,875000000,812500000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLRL,validSlab2RLRRRRLLLRR⟩

def treeSlab2RLRRRRLLL : Tree := .branch .h treeSlab2RLRRRRLLLL treeSlab2RLRRRRLLLR
theorem validSlab2RLRRRRLLL : check treeSlab2RLRRRRLLL ⟨750000000,875000000,750000000,875000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLLL,validSlab2RLRRRRLLLR⟩

def treeSlab2RLRRRRLL : Tree := .branch .b treeSlab2RLRRRRLLL treeSlab2RLRRRRLLR
theorem validSlab2RLRRRRLL : check treeSlab2RLRRRRLL ⟨750000000,1000000000,750000000,875000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLLL,validSlab2RLRRRRLLR⟩

def treeSlab2RLRRRRLRLL : Tree := .branch .h treeSlab2RLRRRRLRLLL treeSlab2RLRRRRLRLLR
theorem validSlab2RLRRRRLRLL : check treeSlab2RLRRRRLRLL ⟨750000000,875000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRLLL,validSlab2RLRRRRLRLLR⟩

def treeSlab2RLRRRRLRL : Tree := .branch .b treeSlab2RLRRRRLRLL treeSlab2RLRRRRLRLR
theorem validSlab2RLRRRRLRL : check treeSlab2RLRRRRLRL ⟨750000000,1000000000,750000000,875000000,375000000,500000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRLL,validSlab2RLRRRRLRLR⟩

def treeSlab2RLRRRRLR : Tree := .branch .j treeSlab2RLRRRRLRL treeSlab2RLRRRRLRR
theorem validSlab2RLRRRRLR : check treeSlab2RLRRRRLR ⟨750000000,1000000000,750000000,875000000,375000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLRL,validSlab2RLRRRRLRR⟩

def treeSlab2RLRRRRL : Tree := .branch .a treeSlab2RLRRRRLL treeSlab2RLRRRRLR
theorem validSlab2RLRRRRL : check treeSlab2RLRRRRL ⟨750000000,1000000000,750000000,875000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRLL,validSlab2RLRRRRLR⟩

def treeSlab2RLRRRRRLL : Tree := .branch .h treeSlab2RLRRRRRLLL treeSlab2RLRRRRRLLR
theorem validSlab2RLRRRRRLL : check treeSlab2RLRRRRRLL ⟨750000000,875000000,875000000,1000000000,250000000,375000000,250000000,375000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLLL,validSlab2RLRRRRRLLR⟩

def treeSlab2RLRRRRRL : Tree := .branch .b treeSlab2RLRRRRRLL treeSlab2RLRRRRRLR
theorem validSlab2RLRRRRRL : check treeSlab2RLRRRRRL ⟨750000000,1000000000,875000000,1000000000,250000000,375000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RLRRRRRLL,validSlab2RLRRRRRLR⟩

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

def treeSlab2RRLLLLLL : Tree := .branch .j treeSlab2RRLLLLLLL treeSlab2RRLLLLLLR
theorem validSlab2RRLLLLLL : check treeSlab2RRLLLLLL ⟨500000000,750000000,500000000,625000000,500000000,625000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLLLL,validSlab2RRLLLLLLR⟩

def treeSlab2RRLLLLL : Tree := .branch .a treeSlab2RRLLLLLL treeSlab2RRLLLLLR
theorem validSlab2RRLLLLL : check treeSlab2RRLLLLL ⟨500000000,750000000,500000000,625000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLLL,validSlab2RRLLLLLR⟩

def treeSlab2RRLLLLRLR : Tree := .branch .b treeSlab2RRLLLLRLRL treeSlab2RRLLLLRLRR
theorem validSlab2RRLLLLRLR : check treeSlab2RRLLLLRLR ⟨500000000,750000000,625000000,750000000,500000000,625000000,125000000,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRLRL,validSlab2RRLLLLRLRR⟩

def treeSlab2RRLLLLRL : Tree := .branch .j treeSlab2RRLLLLRLL treeSlab2RRLLLLRLR
theorem validSlab2RRLLLLRL : check treeSlab2RRLLLLRL ⟨500000000,750000000,625000000,750000000,500000000,625000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRLL,validSlab2RRLLLLRLR⟩

def treeSlab2RRLLLLR : Tree := .branch .a treeSlab2RRLLLLRL treeSlab2RRLLLLRR
theorem validSlab2RRLLLLR : check treeSlab2RRLLLLR ⟨500000000,750000000,625000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLRL,validSlab2RRLLLLRR⟩

def treeSlab2RRLLLL : Tree := .branch .h treeSlab2RRLLLLL treeSlab2RRLLLLR
theorem validSlab2RRLLLL : check treeSlab2RRLLLL ⟨500000000,750000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLLL,validSlab2RRLLLLR⟩

def treeSlab2RRLLLR : Tree := .branch .h treeSlab2RRLLLRL treeSlab2RRLLLRR
theorem validSlab2RRLLLR : check treeSlab2RRLLLR ⟨750000000,1000000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLRL,validSlab2RRLLLRR⟩

def treeSlab2RRLLL : Tree := .branch .b treeSlab2RRLLLL treeSlab2RRLLLR
theorem validSlab2RRLLL : check treeSlab2RRLLL ⟨500000000,1000000000,500000000,750000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLLL,validSlab2RRLLLR⟩

def treeSlab2RRLLR : Tree := .branch .b treeSlab2RRLLRL treeSlab2RRLLRR
theorem validSlab2RRLLR : check treeSlab2RRLLR ⟨500000000,1000000000,500000000,750000000,500000000,750000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLRL,validSlab2RRLLRR⟩

def treeSlab2RRLL : Tree := .branch .j treeSlab2RRLLL treeSlab2RRLLR
theorem validSlab2RRLL : check treeSlab2RRLL ⟨500000000,1000000000,500000000,750000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLLL,validSlab2RRLLR⟩

def treeSlab2RRL : Tree := .branch .a treeSlab2RRLL treeSlab2RRLR
theorem validSlab2RRL : check treeSlab2RRL ⟨500000000,1000000000,500000000,750000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRLL,validSlab2RRLR⟩

def treeSlab2RRRLLL : Tree := .branch .h treeSlab2RRRLLLL treeSlab2RRRLLLR
theorem validSlab2RRRLLL : check treeSlab2RRRLLL ⟨500000000,750000000,750000000,1000000000,500000000,750000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab2RRRLLLL,validSlab2RRRLLLR⟩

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

def treeSlab3LLLRRL : Tree := .branch .h treeSlab3LLLRRLL treeSlab3LLLRRLR
theorem validSlab3LLLRRL : check treeSlab3LLLRRL ⟨1000000000,1500000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRRLL,validSlab3LLLRRLR⟩

def treeSlab3LLLRR : Tree := .branch .b treeSlab3LLLRRL treeSlab3LLLRRR
theorem validSlab3LLLRR : check treeSlab3LLLRR ⟨1000000000,2000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRRL,validSlab3LLLRRR⟩

def treeSlab3LLLR : Tree := .branch .j treeSlab3LLLRL treeSlab3LLLRR
theorem validSlab3LLLR : check treeSlab3LLLR ⟨1000000000,2000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLRL,validSlab3LLLRR⟩

def treeSlab3LLL : Tree := .branch .a treeSlab3LLLL treeSlab3LLLR
theorem validSlab3LLL : check treeSlab3LLL ⟨1000000000,2000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLLL,validSlab3LLLR⟩

def treeSlab3LLRRL : Tree := .branch .b treeSlab3LLRRLL treeSlab3LLRRLR
theorem validSlab3LLRRL : check treeSlab3LLRRL ⟨1000000000,2000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LLRRLL,validSlab3LLRRLR⟩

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

def treeSlab3LRLL : Tree := .branch .j treeSlab3LRLLL treeSlab3LRLLR
theorem validSlab3LRLL : check treeSlab3LRLL ⟨1000000000,2000000000,0,250000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRLLL,validSlab3LRLLR⟩

def treeSlab3LRL : Tree := .branch .a treeSlab3LRLL treeSlab3LRLR
theorem validSlab3LRL : check treeSlab3LRL ⟨1000000000,2000000000,0,250000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRLL,validSlab3LRLR⟩

def treeSlab3LRRL : Tree := .branch .j treeSlab3LRRLL treeSlab3LRRLR
theorem validSlab3LRRL : check treeSlab3LRRL ⟨1000000000,2000000000,250000000,500000000,500000000,750000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRLL,validSlab3LRRLR⟩

def treeSlab3LRR : Tree := .branch .a treeSlab3LRRL treeSlab3LRRR
theorem validSlab3LRR : check treeSlab3LRR ⟨1000000000,2000000000,250000000,500000000,500000000,1000000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRRL,validSlab3LRRR⟩

def treeSlab3LR : Tree := .branch .h treeSlab3LRL treeSlab3LRR
theorem validSlab3LR : check treeSlab3LR ⟨1000000000,2000000000,0,500000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LRL,validSlab3LRR⟩

def treeSlab3L : Tree := .branch .a treeSlab3LL treeSlab3LR
theorem validSlab3L : check treeSlab3L ⟨1000000000,2000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3LL,validSlab3LR⟩

def treeSlab3RLLRLL : Tree := .branch .h treeSlab3RLLRLLL treeSlab3RLLRLLR
theorem validSlab3RLLRLL : check treeSlab3RLLRLL ⟨1000000000,1500000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRLLL,validSlab3RLLRLLR⟩

def treeSlab3RLLRL : Tree := .branch .b treeSlab3RLLRLL treeSlab3RLLRLR
theorem validSlab3RLLRL : check treeSlab3RLLRL ⟨1000000000,2000000000,500000000,750000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLLRLL,validSlab3RLLRLR⟩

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

def treeSlab3RLRRLL : Tree := .branch .h treeSlab3RLRRLLL treeSlab3RLRRLLR
theorem validSlab3RLRRLL : check treeSlab3RLRRLL ⟨1000000000,1500000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRLLL,validSlab3RLRRLLR⟩

def treeSlab3RLRRL : Tree := .branch .b treeSlab3RLRRLL treeSlab3RLRRLR
theorem validSlab3RLRRL : check treeSlab3RLRRL ⟨1000000000,2000000000,750000000,1000000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRLL,validSlab3RLRRLR⟩

def treeSlab3RLRRRLL : Tree := .branch .a treeSlab3RLRRRLLL treeSlab3RLRRRLLR
theorem validSlab3RLRRRLL : check treeSlab3RLRRRLL ⟨1000000000,1500000000,750000000,875000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab3RLRRRLLL,validSlab3RLRRRLLR⟩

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

def treeSlab4LLLLL : Tree := .branch .h treeSlab4LLLLLL treeSlab4LLLLLR
theorem validSlab4LLLLL : check treeSlab4LLLLL ⟨2000000000,3000000000,0,250000000,0,250000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLLL,validSlab4LLLLLR⟩

def treeSlab4LLLL : Tree := .branch .b treeSlab4LLLLL treeSlab4LLLLR
theorem validSlab4LLLL : check treeSlab4LLLL ⟨2000000000,4000000000,0,250000000,0,250000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLLL,validSlab4LLLLR⟩

def treeSlab4LLLRLL : Tree := .branch .h treeSlab4LLLRLLL treeSlab4LLLRLLR
theorem validSlab4LLLRLL : check treeSlab4LLLRLL ⟨2000000000,3000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLLL,validSlab4LLLRLLR⟩

def treeSlab4LLLRL : Tree := .branch .b treeSlab4LLLRLL treeSlab4LLLRLR
theorem validSlab4LLLRL : check treeSlab4LLLRL ⟨2000000000,4000000000,0,250000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRLL,validSlab4LLLRLR⟩

def treeSlab4LLLRRL : Tree := .branch .h treeSlab4LLLRRLL treeSlab4LLLRRLR
theorem validSlab4LLLRRL : check treeSlab4LLLRRL ⟨2000000000,3000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRLL,validSlab4LLLRRLR⟩

def treeSlab4LLLRR : Tree := .branch .b treeSlab4LLLRRL treeSlab4LLLRRR
theorem validSlab4LLLRR : check treeSlab4LLLRR ⟨2000000000,4000000000,0,250000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRRL,validSlab4LLLRRR⟩

def treeSlab4LLLR : Tree := .branch .j treeSlab4LLLRL treeSlab4LLLRR
theorem validSlab4LLLR : check treeSlab4LLLR ⟨2000000000,4000000000,0,250000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLRL,validSlab4LLLRR⟩

def treeSlab4LLL : Tree := .branch .a treeSlab4LLLL treeSlab4LLLR
theorem validSlab4LLL : check treeSlab4LLL ⟨2000000000,4000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLLL,validSlab4LLLR⟩

def treeSlab4LLRRLL : Tree := .branch .h treeSlab4LLRRLLL treeSlab4LLRRLLR
theorem validSlab4LLRRLL : check treeSlab4LLRRLL ⟨2000000000,3000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRLLL,validSlab4LLRRLLR⟩

def treeSlab4LLRRL : Tree := .branch .b treeSlab4LLRRLL treeSlab4LLRRLR
theorem validSlab4LLRRL : check treeSlab4LLRRL ⟨2000000000,4000000000,250000000,500000000,250000000,500000000,0,250000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRLL,validSlab4LLRRLR⟩

def treeSlab4LLRRR : Tree := .branch .b treeSlab4LLRRRL treeSlab4LLRRRR
theorem validSlab4LLRRR : check treeSlab4LLRRR ⟨2000000000,4000000000,250000000,500000000,250000000,500000000,250000000,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRRL,validSlab4LLRRRR⟩

def treeSlab4LLRR : Tree := .branch .j treeSlab4LLRRL treeSlab4LLRRR
theorem validSlab4LLRR : check treeSlab4LLRR ⟨2000000000,4000000000,250000000,500000000,250000000,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRRL,validSlab4LLRRR⟩

def treeSlab4LLR : Tree := .branch .a treeSlab4LLRL treeSlab4LLRR
theorem validSlab4LLR : check treeSlab4LLR ⟨2000000000,4000000000,250000000,500000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLRL,validSlab4LLRR⟩

def treeSlab4LL : Tree := .branch .h treeSlab4LLL treeSlab4LLR
theorem validSlab4LL : check treeSlab4LL ⟨2000000000,4000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LLL,validSlab4LLR⟩

def treeSlab4LR : Tree := .branch .h treeSlab4LRL treeSlab4LRR
theorem validSlab4LR : check treeSlab4LR ⟨2000000000,4000000000,0,500000000,500000000,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LRL,validSlab4LRR⟩

def treeSlab4L : Tree := .branch .a treeSlab4LL treeSlab4LR
theorem validSlab4L : check treeSlab4L ⟨2000000000,4000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4LL,validSlab4LR⟩

def treeSlab4RLL : Tree := .branch .a treeSlab4RLLL treeSlab4RLLR
theorem validSlab4RLL : check treeSlab4RLL ⟨2000000000,4000000000,500000000,750000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RLLL,validSlab4RLLR⟩

def treeSlab4RL : Tree := .branch .h treeSlab4RLL treeSlab4RLR
theorem validSlab4RL : check treeSlab4RL ⟨2000000000,4000000000,500000000,1000000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RLL,validSlab4RLR⟩

def treeSlab4R : Tree := .branch .a treeSlab4RL treeSlab4RR
theorem validSlab4R : check treeSlab4R ⟨2000000000,4000000000,500000000,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4RL,validSlab4RR⟩

def treeSlab4 : Tree := .branch .h treeSlab4L treeSlab4R
theorem validSlab4 : check treeSlab4 ⟨2000000000,4000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab4L,validSlab4R⟩

def treeSlab5LLL : Tree := .branch .a treeSlab5LLLL treeSlab5LLLR
theorem validSlab5LLL : check treeSlab5LLL ⟨4000000000,8000000000,0,250000000,0,500000000,0,500000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLLL,validSlab5LLLR⟩

def treeSlab5LL : Tree := .branch .h treeSlab5LLL treeSlab5LLR
theorem validSlab5LL : check treeSlab5LL ⟨4000000000,8000000000,0,500000000,0,500000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LLL,validSlab5LLR⟩

def treeSlab5L : Tree := .branch .a treeSlab5LL treeSlab5LR
theorem validSlab5L : check treeSlab5L ⟨4000000000,8000000000,0,500000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5LL,validSlab5LR⟩

def treeSlab5 : Tree := .branch .h treeSlab5L treeSlab5R
theorem validSlab5 : check treeSlab5 ⟨4000000000,8000000000,0,1000000000,0,1000000000,0,1000000000⟩ = true := Bool.and_eq_true_iff.mpr ⟨validSlab5L,validSlab5R⟩


end VolumePaper.PairEnd.DirectCover.Suffix.Data
