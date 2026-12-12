module

public import DiskCovering.N23.Root.Realization
public import DiskCovering.N23.Root.Ranges
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Generated bindings to the root's already verified coordinate ranges. -/
namespace DiskCovering.N23.Lower.Candidate.GeometryBounds
open Root (boundaryAt faceWitnessAt)
open Exact.Interval

abbrev PointBox := Bounds × Bounds
def ContainsPoint (b : PointBox) (p : Point) : Prop :=
  Contains b.1 p.1 ∧ Contains b.2 p.2

def centerBox : Fin 23 → PointBox :=
  fun i =>
  match i.val with
  | 0 => (Root.Bounds.Program.bound85,Root.Bounds.Program.bound251)
  | 1 => (Root.Bounds.Program.bound85,Root.Bounds.Program.bound87)
  | 2 => (Root.Bounds.Program.bound98,Root.Bounds.Program.bound26)
  | 3 => (Root.Bounds.Program.bound94,Root.Bounds.Program.bound252)
  | 4 => (Root.Bounds.Program.bound94,Root.Bounds.Program.bound95)
  | 5 => (Root.Bounds.Program.bound29,Root.Bounds.Program.bound253)
  | 6 => (Root.Bounds.Program.bound1,Root.Bounds.Program.bound26)
  | 7 => (Root.Bounds.Program.bound29,Root.Bounds.Program.bound31)
  | 8 => (Root.Bounds.Program.bound216,Root.Bounds.Program.bound218)
  | 9 => (Root.Bounds.Program.bound216,Root.Bounds.Program.bound254)
  | 10 => (Root.Bounds.Program.bound80,Root.Bounds.Program.bound81)
  | 11 => (Root.Bounds.Program.bound175,Root.Bounds.Program.bound177)
  | 12 => (Root.Bounds.Program.bound114,Root.Bounds.Program.bound257)
  | 13 => (Root.Bounds.Program.bound175,Root.Bounds.Program.bound256)
  | 14 => (Root.Bounds.Program.bound80,Root.Bounds.Program.bound255)
  | 15 => (Root.Bounds.Program.bound156,Root.Bounds.Program.bound158)
  | 16 => (Root.Bounds.Program.bound156,Root.Bounds.Program.bound258)
  | 17 => (Root.Bounds.Program.bound114,Root.Bounds.Program.bound115)
  | 18 => (Root.Bounds.Program.bound236,Root.Bounds.Program.bound242)
  | 19 => (Root.Bounds.Program.bound236,Root.Bounds.Program.bound259)
  | 20 => (Root.Bounds.Program.bound63,Root.Bounds.Program.bound86)
  | 21 => (Root.Bounds.Program.bound63,Root.Bounds.Program.bound64)
  | _ => (Root.Bounds.Program.bound34,Root.Bounds.Program.bound26)

theorem centerBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 23) :
    ContainsPoint (centerBox i) (Root.Program.centerAt z i) := by
  fin_cases i
  · exact ⟨Root.RangeBlocks.Program.range85 z hz,Root.RangeBlocks.Program.range251 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range85 z hz,Root.RangeBlocks.Program.range87 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range98 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range94 z hz,Root.RangeBlocks.Program.range252 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range94 z hz,Root.RangeBlocks.Program.range95 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range29 z hz,Root.RangeBlocks.Program.range253 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range29 z hz,Root.RangeBlocks.Program.range31 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range216 z hz,Root.RangeBlocks.Program.range218 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range216 z hz,Root.RangeBlocks.Program.range254 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range80 z hz,Root.RangeBlocks.Program.range81 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range175 z hz,Root.RangeBlocks.Program.range177 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range114 z hz,Root.RangeBlocks.Program.range257 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range175 z hz,Root.RangeBlocks.Program.range256 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range80 z hz,Root.RangeBlocks.Program.range255 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range156 z hz,Root.RangeBlocks.Program.range158 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range156 z hz,Root.RangeBlocks.Program.range258 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range114 z hz,Root.RangeBlocks.Program.range115 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range236 z hz,Root.RangeBlocks.Program.range242 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range236 z hz,Root.RangeBlocks.Program.range259 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range63 z hz,Root.RangeBlocks.Program.range86 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range63 z hz,Root.RangeBlocks.Program.range64 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range34 z hz,Root.RangeBlocks.Program.range26 z hz⟩

def faceWitnessBox : Fin 23 → PointBox :=
  fun i =>
  match i.val with
  | 0 => (Root.Bounds.Program.bound90,Root.Bounds.Program.bound91)
  | 1 => (Root.Bounds.Program.bound260,Root.Bounds.Program.bound261)
  | 2 => (Root.Bounds.Program.bound193,Root.Bounds.Program.bound194)
  | 3 => (Root.Bounds.Program.bound274,Root.Bounds.Program.bound265)
  | 4 => (Root.Bounds.Program.bound270,Root.Bounds.Program.bound283)
  | 5 => (Root.Bounds.Program.bound25,Root.Bounds.Program.bound277)
  | 6 => (Root.Bounds.Program.bound58,Root.Bounds.Program.bound280)
  | 7 => (Root.Bounds.Program.bound266,Root.Bounds.Program.bound281)
  | 8 => (Root.Bounds.Program.bound268,Root.Bounds.Program.bound282)
  | 9 => (Root.Bounds.Program.bound270,Root.Bounds.Program.bound271)
  | 10 => (Root.Bounds.Program.bound272,Root.Bounds.Program.bound273)
  | 11 => (Root.Bounds.Program.bound131,Root.Bounds.Program.bound132)
  | 12 => (Root.Bounds.Program.bound193,Root.Bounds.Program.bound197)
  | 13 => (Root.Bounds.Program.bound131,Root.Bounds.Program.bound135)
  | 14 => (Root.Bounds.Program.bound90,Root.Bounds.Program.bound276)
  | 15 => (Root.Bounds.Program.bound260,Root.Bounds.Program.bound275)
  | 16 => (Root.Bounds.Program.bound272,Root.Bounds.Program.bound284)
  | 17 => (Root.Bounds.Program.bound266,Root.Bounds.Program.bound267)
  | 18 => (Root.Bounds.Program.bound268,Root.Bounds.Program.bound269)
  | 19 => (Root.Bounds.Program.bound58,Root.Bounds.Program.bound59)
  | 20 => (Root.Bounds.Program.bound264,Root.Bounds.Program.bound265)
  | 21 => (Root.Bounds.Program.bound25,Root.Bounds.Program.bound27)
  | _ => (Root.Bounds.Program.bound262,Root.Bounds.Program.bound263)

theorem faceWitnessBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 23) :
    ContainsPoint (faceWitnessBox i) (Root.Program.faceWitnessAt z i) := by
  fin_cases i
  · exact ⟨Root.RangeBlocks.Program.range90 z hz,Root.RangeBlocks.Program.range91 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range260 z hz,Root.RangeBlocks.Program.range261 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range193 z hz,Root.RangeBlocks.Program.range194 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range274 z hz,Root.RangeBlocks.Program.range265 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range270 z hz,Root.RangeBlocks.Program.range283 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range25 z hz,Root.RangeBlocks.Program.range277 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range58 z hz,Root.RangeBlocks.Program.range280 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range266 z hz,Root.RangeBlocks.Program.range281 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range268 z hz,Root.RangeBlocks.Program.range282 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range270 z hz,Root.RangeBlocks.Program.range271 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range272 z hz,Root.RangeBlocks.Program.range273 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range131 z hz,Root.RangeBlocks.Program.range132 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range193 z hz,Root.RangeBlocks.Program.range197 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range131 z hz,Root.RangeBlocks.Program.range135 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range90 z hz,Root.RangeBlocks.Program.range276 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range260 z hz,Root.RangeBlocks.Program.range275 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range272 z hz,Root.RangeBlocks.Program.range284 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range266 z hz,Root.RangeBlocks.Program.range267 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range268 z hz,Root.RangeBlocks.Program.range269 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range58 z hz,Root.RangeBlocks.Program.range59 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range264 z hz,Root.RangeBlocks.Program.range265 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range25 z hz,Root.RangeBlocks.Program.range27 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range262 z hz,Root.RangeBlocks.Program.range263 z hz⟩

def boundaryBox : Fin 15 → PointBox :=
  ![(Root.Bounds.Program.bound231,Root.Bounds.Program.bound233),
    (Root.Bounds.Program.bound190,Root.Bounds.Program.bound192),
    (Root.Bounds.Program.bound171,Root.Bounds.Program.bound173),
    (Root.Bounds.Program.bound128,Root.Bounds.Program.bound130),
    (Root.Bounds.Program.bound111,Root.Bounds.Program.bound113),
    (Root.Bounds.Program.bound77,Root.Bounds.Program.bound79),
    (Root.Bounds.Program.bound55,Root.Bounds.Program.bound57),
    (Root.Bounds.Program.bound55,Root.Bounds.Program.bound78),
    (Root.Bounds.Program.bound77,Root.Bounds.Program.bound112),
    (Root.Bounds.Program.bound111,Root.Bounds.Program.bound129),
    (Root.Bounds.Program.bound128,Root.Bounds.Program.bound172),
    (Root.Bounds.Program.bound171,Root.Bounds.Program.bound191),
    (Root.Bounds.Program.bound190,Root.Bounds.Program.bound232),
    (Root.Bounds.Program.bound231,Root.Bounds.Program.bound245),
    (Root.Bounds.Program.bound5,Root.Bounds.Program.bound26)]

theorem boundaryBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 15) :
    ContainsPoint (boundaryBox i) (Root.Program.boundaryAt z i) := by
  fin_cases i
  · exact ⟨Root.RangeBlocks.Program.range231 z hz,Root.RangeBlocks.Program.range233 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range190 z hz,Root.RangeBlocks.Program.range192 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range171 z hz,Root.RangeBlocks.Program.range173 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range128 z hz,Root.RangeBlocks.Program.range130 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range111 z hz,Root.RangeBlocks.Program.range113 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range77 z hz,Root.RangeBlocks.Program.range79 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range55 z hz,Root.RangeBlocks.Program.range57 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range55 z hz,Root.RangeBlocks.Program.range78 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range77 z hz,Root.RangeBlocks.Program.range112 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range111 z hz,Root.RangeBlocks.Program.range129 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range128 z hz,Root.RangeBlocks.Program.range172 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range171 z hz,Root.RangeBlocks.Program.range191 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range190 z hz,Root.RangeBlocks.Program.range232 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range231 z hz,Root.RangeBlocks.Program.range245 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range5 z hz,Root.RangeBlocks.Program.range26 z hz⟩

def centerDerivativeBox : Fin 4 → Fin 23 → PointBox :=
  let rows : Vector (Vector PointBox 23) 4 :=
    #v[#v[(Root.Bounds.Program.bound1676,Root.Bounds.Program.bound9896), (Root.Bounds.Program.bound1676,Root.Bounds.Program.bound1695), (Root.Bounds.Program.bound1514,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound9897,Root.Bounds.Program.bound9899), (Root.Bounds.Program.bound9897,Root.Bounds.Program.bound9898), (Root.Bounds.Program.bound1522,Root.Bounds.Program.bound9900), (Root.Bounds.Program.bound26,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound1522,Root.Bounds.Program.bound1578), (Root.Bounds.Program.bound1834,Root.Bounds.Program.bound1845), (Root.Bounds.Program.bound1834,Root.Bounds.Program.bound9901), (Root.Bounds.Program.bound1606,Root.Bounds.Program.bound1615), (Root.Bounds.Program.bound1758,Root.Bounds.Program.bound1768), (Root.Bounds.Program.bound1640,Root.Bounds.Program.bound9902), (Root.Bounds.Program.bound1758,Root.Bounds.Program.bound9903), (Root.Bounds.Program.bound1606,Root.Bounds.Program.bound9904), (Root.Bounds.Program.bound1721,Root.Bounds.Program.bound1732), (Root.Bounds.Program.bound1721,Root.Bounds.Program.bound9905), (Root.Bounds.Program.bound1640,Root.Bounds.Program.bound1649), (Root.Bounds.Program.bound1518,Root.Bounds.Program.bound1881), (Root.Bounds.Program.bound1518,Root.Bounds.Program.bound9906), (Root.Bounds.Program.bound1564,Root.Bounds.Program.bound1694), (Root.Bounds.Program.bound1564,Root.Bounds.Program.bound1581), (Root.Bounds.Program.bound1525,Root.Bounds.Program.bound26)],
      #v[(Root.Bounds.Program.bound498,Root.Bounds.Program.bound9907), (Root.Bounds.Program.bound498,Root.Bounds.Program.bound519), (Root.Bounds.Program.bound303,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound9908,Root.Bounds.Program.bound9910), (Root.Bounds.Program.bound9908,Root.Bounds.Program.bound9909), (Root.Bounds.Program.bound336,Root.Bounds.Program.bound9911), (Root.Bounds.Program.bound5,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound336,Root.Bounds.Program.bound400), (Root.Bounds.Program.bound674,Root.Bounds.Program.bound686), (Root.Bounds.Program.bound674,Root.Bounds.Program.bound9912), (Root.Bounds.Program.bound428,Root.Bounds.Program.bound437), (Root.Bounds.Program.bound594,Root.Bounds.Program.bound604), (Root.Bounds.Program.bound462,Root.Bounds.Program.bound9913), (Root.Bounds.Program.bound594,Root.Bounds.Program.bound9914), (Root.Bounds.Program.bound428,Root.Bounds.Program.bound9915), (Root.Bounds.Program.bound556,Root.Bounds.Program.bound568), (Root.Bounds.Program.bound556,Root.Bounds.Program.bound9916), (Root.Bounds.Program.bound462,Root.Bounds.Program.bound471), (Root.Bounds.Program.bound311,Root.Bounds.Program.bound724), (Root.Bounds.Program.bound311,Root.Bounds.Program.bound9917), (Root.Bounds.Program.bound381,Root.Bounds.Program.bound518), (Root.Bounds.Program.bound381,Root.Bounds.Program.bound403), (Root.Bounds.Program.bound340,Root.Bounds.Program.bound26)],
      #v[(Root.Bounds.Program.bound913,Root.Bounds.Program.bound9918), (Root.Bounds.Program.bound913,Root.Bounds.Program.bound930), (Root.Bounds.Program.bound737,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound9919,Root.Bounds.Program.bound9921), (Root.Bounds.Program.bound9919,Root.Bounds.Program.bound9920), (Root.Bounds.Program.bound758,Root.Bounds.Program.bound9922), (Root.Bounds.Program.bound26,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound758,Root.Bounds.Program.bound815), (Root.Bounds.Program.bound1067,Root.Bounds.Program.bound1078), (Root.Bounds.Program.bound1067,Root.Bounds.Program.bound9923), (Root.Bounds.Program.bound843,Root.Bounds.Program.bound852), (Root.Bounds.Program.bound991,Root.Bounds.Program.bound1001), (Root.Bounds.Program.bound877,Root.Bounds.Program.bound9924), (Root.Bounds.Program.bound991,Root.Bounds.Program.bound9925), (Root.Bounds.Program.bound843,Root.Bounds.Program.bound9926), (Root.Bounds.Program.bound954,Root.Bounds.Program.bound965), (Root.Bounds.Program.bound954,Root.Bounds.Program.bound9927), (Root.Bounds.Program.bound877,Root.Bounds.Program.bound886), (Root.Bounds.Program.bound741,Root.Bounds.Program.bound1114), (Root.Bounds.Program.bound741,Root.Bounds.Program.bound9928), (Root.Bounds.Program.bound796,Root.Bounds.Program.bound929), (Root.Bounds.Program.bound796,Root.Bounds.Program.bound818), (Root.Bounds.Program.bound761,Root.Bounds.Program.bound26)],
      #v[(Root.Bounds.Program.bound1291,Root.Bounds.Program.bound9929), (Root.Bounds.Program.bound1291,Root.Bounds.Program.bound1310), (Root.Bounds.Program.bound1141,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound9930,Root.Bounds.Program.bound9932), (Root.Bounds.Program.bound9930,Root.Bounds.Program.bound9931), (Root.Bounds.Program.bound1147,Root.Bounds.Program.bound9911), (Root.Bounds.Program.bound26,Root.Bounds.Program.bound26), (Root.Bounds.Program.bound1147,Root.Bounds.Program.bound400), (Root.Bounds.Program.bound1451,Root.Bounds.Program.bound1462), (Root.Bounds.Program.bound1451,Root.Bounds.Program.bound9933), (Root.Bounds.Program.bound1221,Root.Bounds.Program.bound1230), (Root.Bounds.Program.bound1376,Root.Bounds.Program.bound1385), (Root.Bounds.Program.bound1255,Root.Bounds.Program.bound9934), (Root.Bounds.Program.bound1376,Root.Bounds.Program.bound9935), (Root.Bounds.Program.bound1221,Root.Bounds.Program.bound9936), (Root.Bounds.Program.bound1340,Root.Bounds.Program.bound1351), (Root.Bounds.Program.bound1340,Root.Bounds.Program.bound9937), (Root.Bounds.Program.bound1255,Root.Bounds.Program.bound1264), (Root.Bounds.Program.bound1145,Root.Bounds.Program.bound1498), (Root.Bounds.Program.bound1145,Root.Bounds.Program.bound9938), (Root.Bounds.Program.bound1185,Root.Bounds.Program.bound1309), (Root.Bounds.Program.bound1185,Root.Bounds.Program.bound1196), (Root.Bounds.Program.bound1150,Root.Bounds.Program.bound26)]]
  fun j i => (rows.get j).get i

theorem centerDerivativeBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (j : Fin 4) (i : Fin 23) :
    ContainsPoint (centerDerivativeBox j i) (Root.Program.centerDerivative z j i) := by
  fin_cases j <;> fin_cases i
  · exact ⟨Root.RangeBlocks.Program.range1676 z hz,Root.RangeBlocks.Program.range9896 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1676 z hz,Root.RangeBlocks.Program.range1695 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1514 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9897 z hz,Root.RangeBlocks.Program.range9899 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9897 z hz,Root.RangeBlocks.Program.range9898 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1522 z hz,Root.RangeBlocks.Program.range9900 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range26 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1522 z hz,Root.RangeBlocks.Program.range1578 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1834 z hz,Root.RangeBlocks.Program.range1845 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1834 z hz,Root.RangeBlocks.Program.range9901 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1606 z hz,Root.RangeBlocks.Program.range1615 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1758 z hz,Root.RangeBlocks.Program.range1768 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1640 z hz,Root.RangeBlocks.Program.range9902 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1758 z hz,Root.RangeBlocks.Program.range9903 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1606 z hz,Root.RangeBlocks.Program.range9904 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1721 z hz,Root.RangeBlocks.Program.range1732 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1721 z hz,Root.RangeBlocks.Program.range9905 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1640 z hz,Root.RangeBlocks.Program.range1649 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1518 z hz,Root.RangeBlocks.Program.range1881 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1518 z hz,Root.RangeBlocks.Program.range9906 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1564 z hz,Root.RangeBlocks.Program.range1694 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1564 z hz,Root.RangeBlocks.Program.range1581 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1525 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range498 z hz,Root.RangeBlocks.Program.range9907 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range498 z hz,Root.RangeBlocks.Program.range519 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range303 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9908 z hz,Root.RangeBlocks.Program.range9910 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9908 z hz,Root.RangeBlocks.Program.range9909 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range336 z hz,Root.RangeBlocks.Program.range9911 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range5 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range336 z hz,Root.RangeBlocks.Program.range400 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range674 z hz,Root.RangeBlocks.Program.range686 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range674 z hz,Root.RangeBlocks.Program.range9912 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range428 z hz,Root.RangeBlocks.Program.range437 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range594 z hz,Root.RangeBlocks.Program.range604 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range462 z hz,Root.RangeBlocks.Program.range9913 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range594 z hz,Root.RangeBlocks.Program.range9914 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range428 z hz,Root.RangeBlocks.Program.range9915 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range556 z hz,Root.RangeBlocks.Program.range568 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range556 z hz,Root.RangeBlocks.Program.range9916 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range462 z hz,Root.RangeBlocks.Program.range471 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range311 z hz,Root.RangeBlocks.Program.range724 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range311 z hz,Root.RangeBlocks.Program.range9917 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range381 z hz,Root.RangeBlocks.Program.range518 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range381 z hz,Root.RangeBlocks.Program.range403 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range340 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range913 z hz,Root.RangeBlocks.Program.range9918 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range913 z hz,Root.RangeBlocks.Program.range930 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range737 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9919 z hz,Root.RangeBlocks.Program.range9921 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9919 z hz,Root.RangeBlocks.Program.range9920 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range758 z hz,Root.RangeBlocks.Program.range9922 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range26 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range758 z hz,Root.RangeBlocks.Program.range815 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1067 z hz,Root.RangeBlocks.Program.range1078 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1067 z hz,Root.RangeBlocks.Program.range9923 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range843 z hz,Root.RangeBlocks.Program.range852 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range991 z hz,Root.RangeBlocks.Program.range1001 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range877 z hz,Root.RangeBlocks.Program.range9924 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range991 z hz,Root.RangeBlocks.Program.range9925 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range843 z hz,Root.RangeBlocks.Program.range9926 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range954 z hz,Root.RangeBlocks.Program.range965 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range954 z hz,Root.RangeBlocks.Program.range9927 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range877 z hz,Root.RangeBlocks.Program.range886 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range741 z hz,Root.RangeBlocks.Program.range1114 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range741 z hz,Root.RangeBlocks.Program.range9928 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range796 z hz,Root.RangeBlocks.Program.range929 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range796 z hz,Root.RangeBlocks.Program.range818 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range761 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1291 z hz,Root.RangeBlocks.Program.range9929 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1291 z hz,Root.RangeBlocks.Program.range1310 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1141 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9930 z hz,Root.RangeBlocks.Program.range9932 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range9930 z hz,Root.RangeBlocks.Program.range9931 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1147 z hz,Root.RangeBlocks.Program.range9911 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range26 z hz,Root.RangeBlocks.Program.range26 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1147 z hz,Root.RangeBlocks.Program.range400 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1451 z hz,Root.RangeBlocks.Program.range1462 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1451 z hz,Root.RangeBlocks.Program.range9933 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1221 z hz,Root.RangeBlocks.Program.range1230 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1376 z hz,Root.RangeBlocks.Program.range1385 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1255 z hz,Root.RangeBlocks.Program.range9934 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1376 z hz,Root.RangeBlocks.Program.range9935 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1221 z hz,Root.RangeBlocks.Program.range9936 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1340 z hz,Root.RangeBlocks.Program.range1351 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1340 z hz,Root.RangeBlocks.Program.range9937 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1255 z hz,Root.RangeBlocks.Program.range1264 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1145 z hz,Root.RangeBlocks.Program.range1498 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1145 z hz,Root.RangeBlocks.Program.range9938 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1185 z hz,Root.RangeBlocks.Program.range1309 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1185 z hz,Root.RangeBlocks.Program.range1196 z hz⟩
  · exact ⟨Root.RangeBlocks.Program.range1150 z hz,Root.RangeBlocks.Program.range26 z hz⟩

end DiskCovering.N23.Lower.Candidate.GeometryBounds
