module

public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Domain
public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.NetworkBank.Block000
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Domain
public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.NetworkBank.Block001

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZero
open NetworkBank.B18Actual.NineZero (good0 good1)

def bankList := Exact.Certificate.IndexedBlocks.flattenCheckedLists (Planar.Phases.B18Actual.PhaseSites.approved sampling.val grid) [good0, good1]
def bank : {arr : Array Planar.Phases.B18Actual.PhaseSites.Price // ∀ i : Fin arr.size, Planar.Phases.B18Actual.PhaseSites.approved sampling.val grid arr[i] = true} :=
  ⟨bankList.val.toArray, fun _ => List.all_eq_true.mp bankList.property _ (List.getElem_mem _)⟩
def selected (m : Mode) (w : List Nat) : Nat :=
  match m,group m w with
  | .short,[0,0,4]=>(if (w.take 5).sum≤8 then (if (w.take 6).sum≤10 then (if (w.take 7).sum≤12 then (if (w.take 8).sum≤15 then (if (w.take 8).sum≤14 then 0 else 1) else 2) else 3) else (if (w.take 7).sum≤13 then 4 else 5)) else (if (w.take 4).sum≤6 then (if (w.take 7).sum≤13 then 6 else 7) else 8))
  | .short,[0,0,5]=>(if (w.take 8).sum≤15 then 9 else 10)
  | .short,[0,1,5]=>(if (w.take 6).sum≤11 then (if (w.take 7).sum≤13 then (if (w.take 8).sum≤15 then 11 else 12) else 13) else 14)
  | .short,[1,0,4]=>(if (w.take 5).sum≤8 then (if (w.take 6).sum≤10 then (if (w.take 7).sum≤12 then (if (w.take 8).sum≤15 then 15 else 16) else 17) else 18) else (if (w.take 6).sum≤11 then 19 else 20))
  | .short,[1,0,5]=>(if (w.take 6).sum≤11 then 21 else 22)
  | .short,[1,0,6]=>23
  | .short,[1,1,5]=>(if (w.take 6).sum≤11 then (if (w.take 7).sum≤13 then 24 else 25) else (if (w.take 5).sum≤9 then 26 else 27))
  | .short,[1,1,6]=>28
  | .short,[2,0,4]=>(if (w.take 6).sum≤11 then 29 else 30)
  | .short,[2,1,5]=>31
  | .short,[4,0,6]=>32
  | .short,[7,0,6]=>33
  | .long,[0,0]=>(if (w.take 2).sum≤5 then 34 else (if (w.take 3).sum≤7 then 35 else 36))
  | .long,[1,1]=>(if (w.take 5).sum≤10 then 37 else 38)
  | .long,[1,2]=>(if (w.take 4).sum≤9 then (if (w.take 6).sum≤12 then 39 else 40) else 41)
  | .even,[1,2,3]=>(if (w.take 7).sum≤14 then (if (w.take 5).sum≤9 then (if (w.take 4).sum≤7 then 42 else 43) else (if (w.take 5).sum≤10 then (if (w.take 4).sum≤8 then (if (w.take 4).sum≤7 then 44 else (if (w.take 7).sum≤13 then 45 else (if (w.take 8).sum≤16 then 46 else 47))) else 48) else (if (w.take 4).sum≤8 then 49 else 50))) else (if (w.take 8).sum≤16 then (if (w.take 5).sum≤10 then 51 else 52) else 53))
  | .even,[1,3,2]=>(if (w.take 7).sum≤14 then (if (w.take 5).sum≤10 then (if (w.take 4).sum≤7 then 54 else (if (w.take 5).sum≤9 then 55 else (if (w.take 4).sum≤8 then (if (w.take 8).sum≤16 then 56 else 57) else 58))) else 59) else (if (w.take 8).sum≤16 then 60 else 61))
  | .even,[2,1,3]=>(if (w.take 7).sum≤14 then (if (w.take 8).sum≤16 then (if (w.take 5).sum≤10 then 62 else 63) else 64) else 65)
  | .even,[2,2,2]=>(if (w.take 5).sum≤10 then 66 else (if (w.take 4).sum≤8 then 67 else 68))
  | .even,[2,3,1]=>(if (w.take 4).sum≤8 then 69 else 70)
  | .even,[3,1,2]=>71
  | .even,[3,2,1]=>72
  | .uneven,[7,5,6,1,3,3]=>(if (w.take 5).sum≤10 then 73 else 74)
  | .uneven,[7,5,6,2,2,3]=>75
  | .uneven,[7,5,6,2,3,2]=>(if (w.take 5).sum≤10 then (if (w.take 4).sum≤8 then 76 else 77) else (if (w.take 4).sum≤8 then 78 else 79))
  | .uneven,[7,5,6,3,1,3]=>80
  | .uneven,[7,5,6,3,2,2]=>(if (w.take 5).sum≤10 then 81 else (if (w.take 4).sum≤8 then 82 else 83))
  | .uneven,[7,5,6,3,3,1]=>(if (w.take 5).sum≤10 then 84 else 85)
  | .uneven,[7,6,5,1,3,3]=>86
  | .uneven,[7,6,5,2,2,3]=>(if (w.take 5).sum≤11 then (if (w.take 5).sum≤10 then 87 else 88) else 89)
  | .uneven,[7,6,5,2,3,2]=>(if (w.take 7).sum≤14 then (if (w.take 5).sum≤11 then (if (w.take 5).sum≤10 then 90 else (if (w.take 8).sum≤16 then 91 else 92)) else 93) else (if (w.take 5).sum≤10 then 94 else (if (w.take 5).sum≤11 then 95 else 96)))
  | .uneven,[7,6,5,3,1,3]=>(if (w.take 8).sum≤16 then (if (w.take 5).sum≤10 then 97 else 98) else (if (w.take 7).sum≤14 then 99 else 100))
  | .uneven,[7,6,5,3,2,2]=>(if (w.take 7).sum≤14 then (if (w.take 8).sum≤16 then (if (w.take 8).sum≤15 then 101 else (if (w.take 5).sum≤11 then (if (w.take 5).sum≤10 then 102 else 103) else 104)) else 105) else (if (w.take 4).sum≤9 then (if (w.take 5).sum≤10 then 106 else (if (w.take 4).sum≤8 then 107 else 108)) else 109))
  | .uneven,[7,6,5,3,3,1]=>(if (w.take 7).sum≤14 then (if (w.take 5).sum≤10 then 110 else 111) else (if (w.take 4).sum≤9 then 112 else 113))
  | .uneven,[7,7,4,1,3,3]=>114
  | .uneven,[7,7,4,2,2,3]=>115
  | .uneven,[7,7,4,2,3,2]=>116
  | .uneven,[7,7,4,3,1,3]=>(if (w.take 5).sum≤11 then 117 else 118)
  | .uneven,[7,7,4,3,2,2]=>(if (w.take 5).sum≤11 then (if (w.take 4).sum≤9 then 119 else 120) else 121)
  | .uneven,[7,7,4,3,3,1]=>(if (w.take 5).sum≤11 then 122 else 123)
  | .uneven,[8,3,7,2,3,3]=>124
  | .uneven,[8,3,7,3,2,3]=>125
  | .uneven,[8,3,7,3,3,2]=>126
  | .uneven,[8,4,6,2,3,3]=>(if (w.take 5).sum≤10 then (if (w.take 7).sum≤14 then 127 else 128) else (if (w.take 7).sum≤14 then 129 else 130))
  | .uneven,[8,4,6,3,2,3]=>131
  | .uneven,[8,4,6,3,3,2]=>(if (w.take 4).sum≤9 then 132 else 133)
  | .uneven,[8,5,5,2,3,3]=>(if (w.take 8).sum≤16 then (if (w.take 5).sum≤11 then 134 else 135) else (if (w.take 5).sum≤11 then (if (w.take 5).sum≤10 then 136 else (if (w.take 4).sum≤9 then 137 else 138)) else 139))
  | .uneven,[8,5,5,3,2,3]=>(if (w.take 4).sum≤9 then (if (w.take 8).sum≤16 then 140 else 141) else 142)
  | .uneven,[8,5,5,3,3,2]=>(if (w.take 4).sum≤9 then (if (w.take 8).sum≤16 then 143 else 144) else 145)
  | .uneven,[8,6,4,2,3,3]=>(if (w.take 5).sum≤11 then 146 else 147)
  | .uneven,[8,6,4,3,2,3]=>(if (w.take 7).sum≤15 then 148 else 149)
  | .uneven,[8,6,4,3,3,2]=>(if (w.take 7).sum≤15 then 150 else (if (w.take 5).sum≤12 then 151 else 152))
  | .uneven,[8,7,3,2,3,3]=>153
  | .uneven,[8,7,3,3,2,3]=>154
  | .uneven,[8,7,3,3,3,2]=>155
  | .uneven,[9,3,6,3,3,3]=>156
  | .uneven,[9,4,5,3,3,3]=>157
  | .uneven,[9,5,4,3,3,3]=>158
  | .uneven,[9,6,3,3,3,3]=>159
  | .zero,[0,0,3,9,6,2]=>160
  | .zero,[0,0,4,7,7,1]=>161
  | .zero,[0,0,4,7,7,2]=>(if (w.take 8).sum≤16 then 162 else 163)
  | .zero,[0,0,4,7,7,3]=>(if (w.take 5).sum≤9 then 164 else 165)
  | .zero,[0,0,4,8,6,1]=>(if (w.take 5).sum≤9 then (if (w.take 4).sum≤6 then 166 else 167) else 168)
  | .zero,[0,0,4,8,6,2]=>(if (w.take 7).sum≤14 then (if (w.take 8).sum≤16 then 169 else 170) else 171)
  | .zero,[0,0,4,9,5,1]=>172
  | .zero,[0,0,4,9,5,2]=>173
  | .zero,[0,0,4,9,5,3]=>174
  | .zero,[0,0,5,5,8,2]=>175
  | .zero,[0,0,5,6,7,1]=>(if (w.take 2).sum≤2 then (if (w.take 4).sum≤7 then (if (w.take 5).sum≤9 then 176 else 177) else 178) else (if (w.take 7).sum≤13 then (if (w.take 5).sum≤9 then (if (w.take 5).sum≤8 then 179 else 180) else 181) else (if (w.take 5).sum≤9 then (if (w.take 5).sum≤8 then 182 else 183) else 184)))
  | .zero,[0,0,5,6,7,2]=>(if (w.take 8).sum≤16 then (if (w.take 2).sum≤2 then 185 else 186) else 187)
  | .zero,[0,0,5,7,6,1]=>(if (w.take 2).sum≤2 then (if (w.take 5).sum≤9 then (if (w.take 7).sum≤14 then (if (w.take 7).sum≤13 then 188 else 189) else 190) else (if (w.take 4).sum≤7 then (if (w.take 7).sum≤14 then 191 else 192) else (if (w.take 7).sum≤14 then 193 else 194))) else (if (w.take 5).sum≤9 then (if (w.take 7).sum≤14 then (if (w.take 7).sum≤13 then 195 else 196) else 197) else (if (w.take 4).sum≤7 then (if (w.take 7).sum≤14 then 198 else 199) else (if (w.take 7).sum≤14 then 200 else 201))))
  | .zero,[0,0,5,7,6,2]=>(if (w.take 2).sum≤2 then (if (w.take 5).sum≤10 then (if (w.take 4).sum≤7 then 202 else 203) else 204) else (if (w.take 5).sum≤10 then (if (w.take 4).sum≤7 then 205 else 206) else 207))
  | .zero,[0,0,5,8,5,1]=>208
  | .zero,[0,0,5,8,5,2]=>(if (w.take 2).sum≤2 then 209 else 210)
  | .zero,[0,0,5,9,4,2]=>211
  | .zero,[0,0,6,4,8,2]=>212
  | .zero,[0,0,6,5,7,1]=>(if (w.take 5).sum≤9 then 213 else 214)
  | .zero,[0,0,6,5,7,2]=>(if (w.take 5).sum≤9 then (if (w.take 7).sum≤13 then 215 else 216) else (if (w.take 7).sum≤13 then 217 else 218))
  | .zero,[0,0,6,5,7,3]=>(if (w.take 4).sum≤8 then (if (w.take 5).sum≤9 then 219 else 220) else 221)
  | .zero,[0,0,6,6,6,1]=>(if (w.take 5).sum≤10 then (if (w.take 5).sum≤9 then 222 else (if (w.take 7).sum≤14 then (if (w.take 7).sum≤13 then 223 else (if (w.take 4).sum≤8 then 224 else 225)) else 226)) else 227)
  | .zero,[0,0,6,6,6,2]=>(if (w.take 5).sum≤10 then (if (w.take 5).sum≤9 then (if (w.take 4).sum≤7 then 228 else 229) else (if (w.take 4).sum≤8 then 230 else 231)) else 232)
  | .zero,[0,0,6,7,5,1]=>233
  | .zero,[0,0,6,7,5,2]=>(if (w.take 5).sum≤10 then 234 else 235)
  | .zero,[0,0,6,7,5,3]=>(if (w.take 5).sum≤11 then 236 else 237)
  | .zero,[0,0,6,8,4,2]=>238
  | .zero,[0,0,6,9,3,3]=>239
  | .four,[1,1,6,5,7,1]=>240
  | .four,[1,1,6,6,6,1]=>(if (w.take 5).sum≤10 then (if (w.take 5).sum≤9 then 241 else (if (w.take 7).sum≤14 then 242 else 243)) else 244)
  | .four,[1,1,6,7,5,1]=>245
  | .four,[1,1,7,4,7,1]=>246
  | .four,[1,1,7,5,6,1]=>(if (w.take 5).sum≤10 then (if (w.take 4).sum≤8 then 247 else 248) else 249)
  | .four,[1,1,7,6,5,1]=>(if (w.take 7).sum≤14 then (if (w.take 5).sum≤11 then 250 else 251) else 252)
  | .four,[1,1,7,7,4,1]=>253
  | .four,[1,1,8,4,6,1]=>254
  | .four,[1,1,8,5,5,1]=>255
  | .four,[1,1,8,6,4,1]=>256
  | .four,[1,2,7,4,7,1]=>257
  | .four,[1,2,7,5,6,1]=>258
  | .four,[1,2,7,6,5,1]=>259
  | .four,[1,2,7,7,4,1]=>260
  | .four,[1,2,8,3,7,1]=>261
  | .four,[1,2,8,4,6,1]=>262
  | .four,[1,2,8,5,5,1]=>263
  | .four,[1,2,8,6,4,1]=>264
  | .four,[1,2,8,7,3,1]=>265
  | .four,[1,2,9,3,6,1]=>266
  | .four,[1,2,9,4,5,1]=>267
  | .four,[1,2,9,5,4,1]=>268
  | .four,[1,2,9,6,3,1]=>269
  | .four,[1,3,8,4,6,1]=>270
  | .four,[1,3,8,5,5,1]=>271
  | .four,[1,3,8,6,4,1]=>272
  | .four,[1,3,9,3,6,1]=>273
  | .four,[1,3,9,4,5,1]=>274
  | .four,[1,3,9,5,4,1]=>275
  | .four,[1,3,9,6,3,1]=>276
  | _,_=>bank.val.size

end DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZero
