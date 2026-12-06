import VolumePaper.PairEndFiveForestRawSlots
import VolumePaper.PairEndFiveCoreFastTable

namespace VolumePaper.PairEnd.FiveSpectral.ForestRaw
def entry : Slot→CoreFast.Entry
  | .c0 => CoreFast.c0
  | .c6 => CoreFast.c6
  | .c8 => CoreFast.c8
  | .c10 => CoreFast.c10
  | .c12 => CoreFast.c12
  | .c14 => CoreFast.c14
  | .c16 => CoreFast.c16
  | .c18 => CoreFast.c18
  | .c20 => CoreFast.c20
  | .c22 => CoreFast.c22
  | .c24 => CoreFast.c24
  | .c26 => CoreFast.c26
  | .c28 => CoreFast.c28
  | .c30 => CoreFast.c30
  | .c32 => CoreFast.c32
  | .c36 => CoreFast.c36
  | .c38 => CoreFast.c38
  | .c40 => CoreFast.c40
  | .c44 => CoreFast.c44
  | .c48 => CoreFast.c48
  | .c50 => CoreFast.c50
  | .c66 => CoreFast.c66
  | .c68 => CoreFast.c68
  | .c70 => CoreFast.c70
  | .c72 => CoreFast.c72
  | .c74 => CoreFast.c74
  | .c76 => CoreFast.c76
  | .c78 => CoreFast.c78
  | .c80 => CoreFast.c80
  | .c82 => CoreFast.c82
  | .c84 => CoreFast.c84
  | .c86 => CoreFast.c86
  | .c88 => CoreFast.c88
  | .c89 => CoreFast.c89
  | .c91 => CoreFast.c91
  | .c93 => CoreFast.c93
  | .c95 => CoreFast.c95
  | .c99 => CoreFast.c99
  | .c103 => CoreFast.c103
  | .c104 => CoreFast.c104
  | .c111 => CoreFast.c111
  | .c112 => CoreFast.c112
  | .c122 => CoreFast.c122
  | .c124 => CoreFast.c124
  | .c128 => CoreFast.c128
  | .c134 => CoreFast.c134
  | .c136 => CoreFast.c136
  | .c138 => CoreFast.c138
  | .c140 => CoreFast.c140
  | .c142 => CoreFast.c142
  | .c145 => CoreFast.c145
  | .c149 => CoreFast.c149
  | .c151 => CoreFast.c151
  | .c153 => CoreFast.c153
  | .c155 => CoreFast.c155
  | .c157 => CoreFast.c157
  | .c159 => CoreFast.c159
  | .c166 => CoreFast.c166
  | .c204 => CoreFast.c204
  | .c206 => CoreFast.c206
  | .c210 => CoreFast.c210
  | .c212 => CoreFast.c212
  | .c215 => CoreFast.c215
  | .c223 => CoreFast.c223
  | .c234 => CoreFast.c234
  | .c270 => CoreFast.c270
  | .c272 => CoreFast.c272
  | .c278 => CoreFast.c278
  | .c280 => CoreFast.c280
  | .c282 => CoreFast.c282
  | .c305 => CoreFast.c305
  | .c324 => CoreFast.c324
  | .c326 => CoreFast.c326
def convertCoeff (c : Coeff) : CoreFast.Coeff := ⟨c.n,c.cA,c.cU,c.cZ,c.eA,c.eU,c.eZ,c.dUZ,c.dAZ,c.dAU⟩
def convertTriple (t : Triple) : CoreFast.Triple := ⟨convertCoeff t.a,convertCoeff t.b,convertCoeff t.c⟩
theorem slot_agrees (s : Slot) : convertTriple (slotData s)=(entry s).t := by cases s <;> rfl

end VolumePaper.PairEnd.FiveSpectral.ForestRaw
