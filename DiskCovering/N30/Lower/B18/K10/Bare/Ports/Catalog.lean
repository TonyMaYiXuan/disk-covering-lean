module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.NetworkBank

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts

def book:=Exact.Certificate.IndexedBlocks.ofCheckedLists (Planar.Phases.B18Actual.PhaseSites.approved sampling.val grid) [good0]
def select (mode port : Nat) (w : List Nat) (cut : Nat) : Nat :=
  match mode,port,(w.take port).sum with
  | 0,4,5=>0
  | 0,4,6=>(if (w.take 7).sum≤12 then (if (w.take 7).sum≤11 then (if (w.take 5).sum≤7 then 1 else 2) else (if (w.take 5).sum≤8 then (if (w.take 5).sum≤7 then 3 else (if (w.take 3).sum≤4 then (if (w.take 3).sum≤3 then 4 else (if (w.take 8).sum≤14 then (if (w.take 8).sum≤13 then 5 else (if (w.take 6).sum≤10 then (if (w.take 6).sum≤9 then 6 else 7) else 8)) else 9)) else 10)) else 11)) else 12)
  | 0,4,7=>(if (w.take 7).sum≤12 then (if (w.take 5).sum≤8 then (if (w.take 3).sum≤4 then 13 else 14) else 15) else 16)
  | 1,4,5=>17
  | 1,4,6=>(if (w.take 9).sum≤15 then (if (w.take 7).sum≤10 then 18 else 19) else (if (w.take 6).sum≤8 then (if (w.take 3).sum≤3 then 20 else 21) else 22))
  | 1,4,7=>(if (w.take 9).sum≤15 then (if (w.take 3).sum≤4 then (if (w.take 7).sum≤11 then 23 else 24) else 25) else (if (w.take 7).sum≤11 then (if (w.take 8).sum≤13 then (if (w.take 6).sum≤8 then 26 else (if (w.take 7).sum≤10 then 27 else (if (w.take 6).sum≤9 then (if (w.take 3).sum≤4 then 28 else 29) else 30))) else (if (w.take 6).sum≤8 then 31 else (if (w.take 6).sum≤9 then (if (w.take 3).sum≤4 then 32 else 33) else 34))) else (if (w.take 6).sum≤9 then 35 else 36)))
  | 1,4,8=>(if (w.take 7).sum≤11 then 37 else (if (w.take 7).sum≤12 then (if (w.take 2).sum≤2 then (if (w.take 8).sum≤14 then (if (w.take 8).sum≤13 then 38 else (if (w.take 6).sum≤10 then 39 else 40)) else 41) else 42) else 43))
  | 1,4,9=>44
  | 1,5,6=>45
  | 1,5,7=>(if (w.take 8).sum≤12 then 46 else 47)
  | 1,5,8=>(if (w.take 4).sum≤5 then (if (w.take 2).sum≤1 then (if (w.take 7).sum≤10 then 48 else (if (w.take 8).sum≤13 then 49 else 50)) else (if (w.take 7).sum≤10 then (if (w.take 8).sum≤12 then 51 else 52) else (if (w.take 3).sum≤3 then 53 else (if (w.take 8).sum≤13 then 54 else 55)))) else (if (w.take 3).sum≤3 then (if (w.take 2).sum≤1 then (if (w.take 7).sum≤10 then 56 else 57) else (if (w.take 7).sum≤10 then 58 else 59)) else (if (w.take 7).sum≤10 then (if (w.take 8).sum≤12 then 60 else 61) else (if (w.take 8).sum≤13 then 62 else 63))))
  | 1,5,9=>(if (w.take 8).sum≤13 then (if (w.take 9).sum≤15 then (if (w.take 7).sum≤11 then 64 else (if (w.take 2).sum≤1 then 65 else (if (w.take 4).sum≤6 then 66 else 67))) else (if (w.take 7).sum≤11 then 68 else (if (w.take 2).sum≤1 then 69 else (if (w.take 4).sum≤6 then 70 else 71)))) else (if (w.take 7).sum≤11 then (if (w.take 2).sum≤1 then 72 else (if (w.take 9).sum≤15 then (if (w.take 4).sum≤6 then 73 else 74) else 75)) else (if (w.take 3).sum≤3 then 76 else (if (w.take 9).sum≤15 then 77 else 78))))
  | 2,4,6=>(if (w.take 7).sum≤10 then (if cut≤13 then 79 else 80) else 81)
  | 2,4,7=>(if cut≤5 then (if (w.take 8).sum≤13 then 82 else 83) else (if cut≤12 then (if cut≤10 then (if cut≤8 then 84 else 85) else 86) else (if cut≤14 then 87 else 88)))
  | 2,4,8=>(if cut≤3 then (if cut≤1 then 89 else 90) else 91)
  | 2,5,7=>(if cut≤11 then (if cut≤8 then 92 else 93) else 94)
  | 2,5,8=>(if cut≤9 then (if cut≤5 then (if cut≤3 then (if (w.take 7).sum≤10 then (if (w.take 2).sum≤1 then 95 else (if cut≤2 then (if cut≤0 then 96 else 97) else 98)) else (if cut≤2 then (if cut≤1 then (if (w.take 9).sum≤15 then 99 else 100) else 101) else 102)) else (if cut≤4 then 103 else 104)) else (if (w.take 9).sum≤15 then (if (w.take 4).sum≤5 then (if cut≤6 then 105 else 106) else (if cut≤8 then (if (w.take 7).sum≤10 then 107 else 108) else 109)) else (if (w.take 8).sum≤13 then (if (w.take 4).sum≤5 then 110 else (if (w.take 3).sum≤3 then 111 else (if (w.take 7).sum≤10 then 112 else 113))) else (if (w.take 2).sum≤1 then (if cut≤8 then 114 else 115) else (if cut≤8 then (if cut≤6 then 116 else 117) else 118))))) else (if (w.take 3).sum≤3 then (if (w.take 4).sum≤5 then (if (w.take 2).sum≤1 then (if cut≤13 then (if cut≤11 then 119 else 120) else 121) else (if cut≤13 then (if cut≤11 then 122 else (if cut≤12 then 123 else 124)) else 125)) else (if (w.take 2).sum≤1 then (if cut≤13 then (if cut≤11 then 126 else 127) else 128) else (if cut≤13 then (if cut≤11 then 129 else 130) else 131))) else (if cut≤13 then (if cut≤11 then (if cut≤10 then 132 else (if (w.take 9).sum≤15 then 133 else (if (w.take 4).sum≤5 then 134 else 135))) else (if (w.take 8).sum≤12 then (if cut≤12 then (if (w.take 4).sum≤5 then 136 else 137) else (if (w.take 4).sum≤5 then 138 else 139)) else (if (w.take 7).sum≤10 then 140 else (if cut≤12 then 141 else 142)))) else (if cut≤15 then (if (w.take 7).sum≤10 then (if (w.take 8).sum≤12 then 143 else (if cut≤14 then 144 else 145)) else (if cut≤14 then 146 else 147)) else 148))))
  | 2,5,9=>(if (w.take 8).sum≤13 then (if cut≤7 then (if cut≤4 then (if cut≤2 then (if cut≤1 then 149 else 150) else (if (w.take 3).sum≤3 then 151 else 152)) else (if (w.take 9).sum≤15 then (if cut≤6 then 153 else 154) else (if cut≤6 then 155 else 156))) else (if cut≤13 then (if cut≤10 then (if (w.take 4).sum≤6 then 157 else 158) else (if (w.take 4).sum≤6 then (if cut≤11 then 159 else 160) else 161)) else (if (w.take 9).sum≤15 then (if cut≤15 then 162 else 163) else 164))) else (if cut≤7 then (if cut≤4 then (if cut≤2 then (if cut≤1 then 165 else 166) else (if (w.take 7).sum≤11 then 167 else 168)) else (if (w.take 7).sum≤11 then (if cut≤6 then 169 else 170) else (if cut≤6 then 171 else 172))) else (if cut≤11 then (if (w.take 7).sum≤11 then 173 else (if cut≤9 then 174 else 175)) else (if cut≤14 then (if (w.take 4).sum≤6 then (if cut≤12 then 176 else 177) else 178) else (if (w.take 4).sum≤6 then 179 else 180)))))
  | _,_,_=>book.val.size

end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts
