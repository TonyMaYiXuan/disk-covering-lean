module

public import DiskCovering.N23.Root.Realization
public import DiskCovering.N23.Root.Ranges
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

open DiskCovering.N23.Internal (radius centers)

/-! Generated bindings to the root's already verified coordinate ranges. -/
namespace DiskCovering.N23.Candidate.GeometryBounds
open DiskCovering.Interval

abbrev PointBox := Bounds × Bounds
def ContainsPoint (b : PointBox) (p : Point) : Prop :=
  Contains b.1 p.1 ∧ Contains b.2 p.2

def centerBox : Fin 23 → PointBox :=
  ![(Root.Program.bound85,Root.Program.bound251),
    (Root.Program.bound85,Root.Program.bound87),
    (Root.Program.bound98,Root.Program.bound26),
    (Root.Program.bound94,Root.Program.bound252),
    (Root.Program.bound94,Root.Program.bound95),
    (Root.Program.bound29,Root.Program.bound253),
    (Root.Program.bound1,Root.Program.bound26),
    (Root.Program.bound29,Root.Program.bound31),
    (Root.Program.bound216,Root.Program.bound218),
    (Root.Program.bound216,Root.Program.bound254),
    (Root.Program.bound80,Root.Program.bound81),
    (Root.Program.bound175,Root.Program.bound177),
    (Root.Program.bound114,Root.Program.bound257),
    (Root.Program.bound175,Root.Program.bound256),
    (Root.Program.bound80,Root.Program.bound255),
    (Root.Program.bound156,Root.Program.bound158),
    (Root.Program.bound156,Root.Program.bound258),
    (Root.Program.bound114,Root.Program.bound115),
    (Root.Program.bound236,Root.Program.bound242),
    (Root.Program.bound236,Root.Program.bound259),
    (Root.Program.bound63,Root.Program.bound86),
    (Root.Program.bound63,Root.Program.bound64),
    (Root.Program.bound34,Root.Program.bound26)]

theorem centerBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 23) :
    ContainsPoint (centerBox i) (Root.Program.centerAt z i) := by
  fin_cases i
  · exact ⟨Root.Program.range85 z hz,Root.Program.range251 z hz⟩
  · exact ⟨Root.Program.range85 z hz,Root.Program.range87 z hz⟩
  · exact ⟨Root.Program.range98 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range94 z hz,Root.Program.range252 z hz⟩
  · exact ⟨Root.Program.range94 z hz,Root.Program.range95 z hz⟩
  · exact ⟨Root.Program.range29 z hz,Root.Program.range253 z hz⟩
  · exact ⟨Root.Program.range1 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range29 z hz,Root.Program.range31 z hz⟩
  · exact ⟨Root.Program.range216 z hz,Root.Program.range218 z hz⟩
  · exact ⟨Root.Program.range216 z hz,Root.Program.range254 z hz⟩
  · exact ⟨Root.Program.range80 z hz,Root.Program.range81 z hz⟩
  · exact ⟨Root.Program.range175 z hz,Root.Program.range177 z hz⟩
  · exact ⟨Root.Program.range114 z hz,Root.Program.range257 z hz⟩
  · exact ⟨Root.Program.range175 z hz,Root.Program.range256 z hz⟩
  · exact ⟨Root.Program.range80 z hz,Root.Program.range255 z hz⟩
  · exact ⟨Root.Program.range156 z hz,Root.Program.range158 z hz⟩
  · exact ⟨Root.Program.range156 z hz,Root.Program.range258 z hz⟩
  · exact ⟨Root.Program.range114 z hz,Root.Program.range115 z hz⟩
  · exact ⟨Root.Program.range236 z hz,Root.Program.range242 z hz⟩
  · exact ⟨Root.Program.range236 z hz,Root.Program.range259 z hz⟩
  · exact ⟨Root.Program.range63 z hz,Root.Program.range86 z hz⟩
  · exact ⟨Root.Program.range63 z hz,Root.Program.range64 z hz⟩
  · exact ⟨Root.Program.range34 z hz,Root.Program.range26 z hz⟩

def faceWitnessBox : Fin 23 → PointBox :=
  ![(Root.Program.bound90,Root.Program.bound91),
    (Root.Program.bound260,Root.Program.bound261),
    (Root.Program.bound193,Root.Program.bound194),
    (Root.Program.bound274,Root.Program.bound265),
    (Root.Program.bound270,Root.Program.bound283),
    (Root.Program.bound25,Root.Program.bound277),
    (Root.Program.bound58,Root.Program.bound280),
    (Root.Program.bound266,Root.Program.bound281),
    (Root.Program.bound268,Root.Program.bound282),
    (Root.Program.bound270,Root.Program.bound271),
    (Root.Program.bound272,Root.Program.bound273),
    (Root.Program.bound131,Root.Program.bound132),
    (Root.Program.bound193,Root.Program.bound197),
    (Root.Program.bound131,Root.Program.bound135),
    (Root.Program.bound90,Root.Program.bound276),
    (Root.Program.bound260,Root.Program.bound275),
    (Root.Program.bound272,Root.Program.bound284),
    (Root.Program.bound266,Root.Program.bound267),
    (Root.Program.bound268,Root.Program.bound269),
    (Root.Program.bound58,Root.Program.bound59),
    (Root.Program.bound264,Root.Program.bound265),
    (Root.Program.bound25,Root.Program.bound27),
    (Root.Program.bound262,Root.Program.bound263)]

theorem faceWitnessBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 23) :
    ContainsPoint (faceWitnessBox i) (Root.Program.faceWitnessAt z i) := by
  fin_cases i
  · exact ⟨Root.Program.range90 z hz,Root.Program.range91 z hz⟩
  · exact ⟨Root.Program.range260 z hz,Root.Program.range261 z hz⟩
  · exact ⟨Root.Program.range193 z hz,Root.Program.range194 z hz⟩
  · exact ⟨Root.Program.range274 z hz,Root.Program.range265 z hz⟩
  · exact ⟨Root.Program.range270 z hz,Root.Program.range283 z hz⟩
  · exact ⟨Root.Program.range25 z hz,Root.Program.range277 z hz⟩
  · exact ⟨Root.Program.range58 z hz,Root.Program.range280 z hz⟩
  · exact ⟨Root.Program.range266 z hz,Root.Program.range281 z hz⟩
  · exact ⟨Root.Program.range268 z hz,Root.Program.range282 z hz⟩
  · exact ⟨Root.Program.range270 z hz,Root.Program.range271 z hz⟩
  · exact ⟨Root.Program.range272 z hz,Root.Program.range273 z hz⟩
  · exact ⟨Root.Program.range131 z hz,Root.Program.range132 z hz⟩
  · exact ⟨Root.Program.range193 z hz,Root.Program.range197 z hz⟩
  · exact ⟨Root.Program.range131 z hz,Root.Program.range135 z hz⟩
  · exact ⟨Root.Program.range90 z hz,Root.Program.range276 z hz⟩
  · exact ⟨Root.Program.range260 z hz,Root.Program.range275 z hz⟩
  · exact ⟨Root.Program.range272 z hz,Root.Program.range284 z hz⟩
  · exact ⟨Root.Program.range266 z hz,Root.Program.range267 z hz⟩
  · exact ⟨Root.Program.range268 z hz,Root.Program.range269 z hz⟩
  · exact ⟨Root.Program.range58 z hz,Root.Program.range59 z hz⟩
  · exact ⟨Root.Program.range264 z hz,Root.Program.range265 z hz⟩
  · exact ⟨Root.Program.range25 z hz,Root.Program.range27 z hz⟩
  · exact ⟨Root.Program.range262 z hz,Root.Program.range263 z hz⟩

def boundaryBox : Fin 15 → PointBox :=
  ![(Root.Program.bound231,Root.Program.bound233),
    (Root.Program.bound190,Root.Program.bound192),
    (Root.Program.bound171,Root.Program.bound173),
    (Root.Program.bound128,Root.Program.bound130),
    (Root.Program.bound111,Root.Program.bound113),
    (Root.Program.bound77,Root.Program.bound79),
    (Root.Program.bound55,Root.Program.bound57),
    (Root.Program.bound55,Root.Program.bound78),
    (Root.Program.bound77,Root.Program.bound112),
    (Root.Program.bound111,Root.Program.bound129),
    (Root.Program.bound128,Root.Program.bound172),
    (Root.Program.bound171,Root.Program.bound191),
    (Root.Program.bound190,Root.Program.bound232),
    (Root.Program.bound231,Root.Program.bound245),
    (Root.Program.bound5,Root.Program.bound26)]

theorem boundaryBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 15) :
    ContainsPoint (boundaryBox i) (Root.Program.boundaryAt z i) := by
  fin_cases i
  · exact ⟨Root.Program.range231 z hz,Root.Program.range233 z hz⟩
  · exact ⟨Root.Program.range190 z hz,Root.Program.range192 z hz⟩
  · exact ⟨Root.Program.range171 z hz,Root.Program.range173 z hz⟩
  · exact ⟨Root.Program.range128 z hz,Root.Program.range130 z hz⟩
  · exact ⟨Root.Program.range111 z hz,Root.Program.range113 z hz⟩
  · exact ⟨Root.Program.range77 z hz,Root.Program.range79 z hz⟩
  · exact ⟨Root.Program.range55 z hz,Root.Program.range57 z hz⟩
  · exact ⟨Root.Program.range55 z hz,Root.Program.range78 z hz⟩
  · exact ⟨Root.Program.range77 z hz,Root.Program.range112 z hz⟩
  · exact ⟨Root.Program.range111 z hz,Root.Program.range129 z hz⟩
  · exact ⟨Root.Program.range128 z hz,Root.Program.range172 z hz⟩
  · exact ⟨Root.Program.range171 z hz,Root.Program.range191 z hz⟩
  · exact ⟨Root.Program.range190 z hz,Root.Program.range232 z hz⟩
  · exact ⟨Root.Program.range231 z hz,Root.Program.range245 z hz⟩
  · exact ⟨Root.Program.range5 z hz,Root.Program.range26 z hz⟩

def centerDerivativeBox : Fin 4 → Fin 23 → PointBox :=
  let rows : Vector (Vector PointBox 23) 4 :=
    #v[#v[(Root.Program.bound1676,Root.Program.bound9896), (Root.Program.bound1676,Root.Program.bound1695), (Root.Program.bound1514,Root.Program.bound26), (Root.Program.bound9897,Root.Program.bound9899), (Root.Program.bound9897,Root.Program.bound9898), (Root.Program.bound1522,Root.Program.bound9900), (Root.Program.bound26,Root.Program.bound26), (Root.Program.bound1522,Root.Program.bound1578), (Root.Program.bound1834,Root.Program.bound1845), (Root.Program.bound1834,Root.Program.bound9901), (Root.Program.bound1606,Root.Program.bound1615), (Root.Program.bound1758,Root.Program.bound1768), (Root.Program.bound1640,Root.Program.bound9902), (Root.Program.bound1758,Root.Program.bound9903), (Root.Program.bound1606,Root.Program.bound9904), (Root.Program.bound1721,Root.Program.bound1732), (Root.Program.bound1721,Root.Program.bound9905), (Root.Program.bound1640,Root.Program.bound1649), (Root.Program.bound1518,Root.Program.bound1881), (Root.Program.bound1518,Root.Program.bound9906), (Root.Program.bound1564,Root.Program.bound1694), (Root.Program.bound1564,Root.Program.bound1581), (Root.Program.bound1525,Root.Program.bound26)],
      #v[(Root.Program.bound498,Root.Program.bound9907), (Root.Program.bound498,Root.Program.bound519), (Root.Program.bound303,Root.Program.bound26), (Root.Program.bound9908,Root.Program.bound9910), (Root.Program.bound9908,Root.Program.bound9909), (Root.Program.bound336,Root.Program.bound9911), (Root.Program.bound5,Root.Program.bound26), (Root.Program.bound336,Root.Program.bound400), (Root.Program.bound674,Root.Program.bound686), (Root.Program.bound674,Root.Program.bound9912), (Root.Program.bound428,Root.Program.bound437), (Root.Program.bound594,Root.Program.bound604), (Root.Program.bound462,Root.Program.bound9913), (Root.Program.bound594,Root.Program.bound9914), (Root.Program.bound428,Root.Program.bound9915), (Root.Program.bound556,Root.Program.bound568), (Root.Program.bound556,Root.Program.bound9916), (Root.Program.bound462,Root.Program.bound471), (Root.Program.bound311,Root.Program.bound724), (Root.Program.bound311,Root.Program.bound9917), (Root.Program.bound381,Root.Program.bound518), (Root.Program.bound381,Root.Program.bound403), (Root.Program.bound340,Root.Program.bound26)],
      #v[(Root.Program.bound913,Root.Program.bound9918), (Root.Program.bound913,Root.Program.bound930), (Root.Program.bound737,Root.Program.bound26), (Root.Program.bound9919,Root.Program.bound9921), (Root.Program.bound9919,Root.Program.bound9920), (Root.Program.bound758,Root.Program.bound9922), (Root.Program.bound26,Root.Program.bound26), (Root.Program.bound758,Root.Program.bound815), (Root.Program.bound1067,Root.Program.bound1078), (Root.Program.bound1067,Root.Program.bound9923), (Root.Program.bound843,Root.Program.bound852), (Root.Program.bound991,Root.Program.bound1001), (Root.Program.bound877,Root.Program.bound9924), (Root.Program.bound991,Root.Program.bound9925), (Root.Program.bound843,Root.Program.bound9926), (Root.Program.bound954,Root.Program.bound965), (Root.Program.bound954,Root.Program.bound9927), (Root.Program.bound877,Root.Program.bound886), (Root.Program.bound741,Root.Program.bound1114), (Root.Program.bound741,Root.Program.bound9928), (Root.Program.bound796,Root.Program.bound929), (Root.Program.bound796,Root.Program.bound818), (Root.Program.bound761,Root.Program.bound26)],
      #v[(Root.Program.bound1291,Root.Program.bound9929), (Root.Program.bound1291,Root.Program.bound1310), (Root.Program.bound1141,Root.Program.bound26), (Root.Program.bound9930,Root.Program.bound9932), (Root.Program.bound9930,Root.Program.bound9931), (Root.Program.bound1147,Root.Program.bound9911), (Root.Program.bound26,Root.Program.bound26), (Root.Program.bound1147,Root.Program.bound400), (Root.Program.bound1451,Root.Program.bound1462), (Root.Program.bound1451,Root.Program.bound9933), (Root.Program.bound1221,Root.Program.bound1230), (Root.Program.bound1376,Root.Program.bound1385), (Root.Program.bound1255,Root.Program.bound9934), (Root.Program.bound1376,Root.Program.bound9935), (Root.Program.bound1221,Root.Program.bound9936), (Root.Program.bound1340,Root.Program.bound1351), (Root.Program.bound1340,Root.Program.bound9937), (Root.Program.bound1255,Root.Program.bound1264), (Root.Program.bound1145,Root.Program.bound1498), (Root.Program.bound1145,Root.Program.bound9938), (Root.Program.bound1185,Root.Program.bound1309), (Root.Program.bound1185,Root.Program.bound1196), (Root.Program.bound1150,Root.Program.bound26)]]
  fun j i => (rows.get j).get i

theorem centerDerivativeBox_contains (z : Root.Vector) (hz : z ∈ Root.RootBox) (j : Fin 4) (i : Fin 23) :
    ContainsPoint (centerDerivativeBox j i) (Root.Program.centerDerivative z j i) := by
  fin_cases j <;> fin_cases i
  · exact ⟨Root.Program.range1676 z hz,Root.Program.range9896 z hz⟩
  · exact ⟨Root.Program.range1676 z hz,Root.Program.range1695 z hz⟩
  · exact ⟨Root.Program.range1514 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range9897 z hz,Root.Program.range9899 z hz⟩
  · exact ⟨Root.Program.range9897 z hz,Root.Program.range9898 z hz⟩
  · exact ⟨Root.Program.range1522 z hz,Root.Program.range9900 z hz⟩
  · exact ⟨Root.Program.range26 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range1522 z hz,Root.Program.range1578 z hz⟩
  · exact ⟨Root.Program.range1834 z hz,Root.Program.range1845 z hz⟩
  · exact ⟨Root.Program.range1834 z hz,Root.Program.range9901 z hz⟩
  · exact ⟨Root.Program.range1606 z hz,Root.Program.range1615 z hz⟩
  · exact ⟨Root.Program.range1758 z hz,Root.Program.range1768 z hz⟩
  · exact ⟨Root.Program.range1640 z hz,Root.Program.range9902 z hz⟩
  · exact ⟨Root.Program.range1758 z hz,Root.Program.range9903 z hz⟩
  · exact ⟨Root.Program.range1606 z hz,Root.Program.range9904 z hz⟩
  · exact ⟨Root.Program.range1721 z hz,Root.Program.range1732 z hz⟩
  · exact ⟨Root.Program.range1721 z hz,Root.Program.range9905 z hz⟩
  · exact ⟨Root.Program.range1640 z hz,Root.Program.range1649 z hz⟩
  · exact ⟨Root.Program.range1518 z hz,Root.Program.range1881 z hz⟩
  · exact ⟨Root.Program.range1518 z hz,Root.Program.range9906 z hz⟩
  · exact ⟨Root.Program.range1564 z hz,Root.Program.range1694 z hz⟩
  · exact ⟨Root.Program.range1564 z hz,Root.Program.range1581 z hz⟩
  · exact ⟨Root.Program.range1525 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range498 z hz,Root.Program.range9907 z hz⟩
  · exact ⟨Root.Program.range498 z hz,Root.Program.range519 z hz⟩
  · exact ⟨Root.Program.range303 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range9908 z hz,Root.Program.range9910 z hz⟩
  · exact ⟨Root.Program.range9908 z hz,Root.Program.range9909 z hz⟩
  · exact ⟨Root.Program.range336 z hz,Root.Program.range9911 z hz⟩
  · exact ⟨Root.Program.range5 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range336 z hz,Root.Program.range400 z hz⟩
  · exact ⟨Root.Program.range674 z hz,Root.Program.range686 z hz⟩
  · exact ⟨Root.Program.range674 z hz,Root.Program.range9912 z hz⟩
  · exact ⟨Root.Program.range428 z hz,Root.Program.range437 z hz⟩
  · exact ⟨Root.Program.range594 z hz,Root.Program.range604 z hz⟩
  · exact ⟨Root.Program.range462 z hz,Root.Program.range9913 z hz⟩
  · exact ⟨Root.Program.range594 z hz,Root.Program.range9914 z hz⟩
  · exact ⟨Root.Program.range428 z hz,Root.Program.range9915 z hz⟩
  · exact ⟨Root.Program.range556 z hz,Root.Program.range568 z hz⟩
  · exact ⟨Root.Program.range556 z hz,Root.Program.range9916 z hz⟩
  · exact ⟨Root.Program.range462 z hz,Root.Program.range471 z hz⟩
  · exact ⟨Root.Program.range311 z hz,Root.Program.range724 z hz⟩
  · exact ⟨Root.Program.range311 z hz,Root.Program.range9917 z hz⟩
  · exact ⟨Root.Program.range381 z hz,Root.Program.range518 z hz⟩
  · exact ⟨Root.Program.range381 z hz,Root.Program.range403 z hz⟩
  · exact ⟨Root.Program.range340 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range913 z hz,Root.Program.range9918 z hz⟩
  · exact ⟨Root.Program.range913 z hz,Root.Program.range930 z hz⟩
  · exact ⟨Root.Program.range737 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range9919 z hz,Root.Program.range9921 z hz⟩
  · exact ⟨Root.Program.range9919 z hz,Root.Program.range9920 z hz⟩
  · exact ⟨Root.Program.range758 z hz,Root.Program.range9922 z hz⟩
  · exact ⟨Root.Program.range26 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range758 z hz,Root.Program.range815 z hz⟩
  · exact ⟨Root.Program.range1067 z hz,Root.Program.range1078 z hz⟩
  · exact ⟨Root.Program.range1067 z hz,Root.Program.range9923 z hz⟩
  · exact ⟨Root.Program.range843 z hz,Root.Program.range852 z hz⟩
  · exact ⟨Root.Program.range991 z hz,Root.Program.range1001 z hz⟩
  · exact ⟨Root.Program.range877 z hz,Root.Program.range9924 z hz⟩
  · exact ⟨Root.Program.range991 z hz,Root.Program.range9925 z hz⟩
  · exact ⟨Root.Program.range843 z hz,Root.Program.range9926 z hz⟩
  · exact ⟨Root.Program.range954 z hz,Root.Program.range965 z hz⟩
  · exact ⟨Root.Program.range954 z hz,Root.Program.range9927 z hz⟩
  · exact ⟨Root.Program.range877 z hz,Root.Program.range886 z hz⟩
  · exact ⟨Root.Program.range741 z hz,Root.Program.range1114 z hz⟩
  · exact ⟨Root.Program.range741 z hz,Root.Program.range9928 z hz⟩
  · exact ⟨Root.Program.range796 z hz,Root.Program.range929 z hz⟩
  · exact ⟨Root.Program.range796 z hz,Root.Program.range818 z hz⟩
  · exact ⟨Root.Program.range761 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range1291 z hz,Root.Program.range9929 z hz⟩
  · exact ⟨Root.Program.range1291 z hz,Root.Program.range1310 z hz⟩
  · exact ⟨Root.Program.range1141 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range9930 z hz,Root.Program.range9932 z hz⟩
  · exact ⟨Root.Program.range9930 z hz,Root.Program.range9931 z hz⟩
  · exact ⟨Root.Program.range1147 z hz,Root.Program.range9911 z hz⟩
  · exact ⟨Root.Program.range26 z hz,Root.Program.range26 z hz⟩
  · exact ⟨Root.Program.range1147 z hz,Root.Program.range400 z hz⟩
  · exact ⟨Root.Program.range1451 z hz,Root.Program.range1462 z hz⟩
  · exact ⟨Root.Program.range1451 z hz,Root.Program.range9933 z hz⟩
  · exact ⟨Root.Program.range1221 z hz,Root.Program.range1230 z hz⟩
  · exact ⟨Root.Program.range1376 z hz,Root.Program.range1385 z hz⟩
  · exact ⟨Root.Program.range1255 z hz,Root.Program.range9934 z hz⟩
  · exact ⟨Root.Program.range1376 z hz,Root.Program.range9935 z hz⟩
  · exact ⟨Root.Program.range1221 z hz,Root.Program.range9936 z hz⟩
  · exact ⟨Root.Program.range1340 z hz,Root.Program.range1351 z hz⟩
  · exact ⟨Root.Program.range1340 z hz,Root.Program.range9937 z hz⟩
  · exact ⟨Root.Program.range1255 z hz,Root.Program.range1264 z hz⟩
  · exact ⟨Root.Program.range1145 z hz,Root.Program.range1498 z hz⟩
  · exact ⟨Root.Program.range1145 z hz,Root.Program.range9938 z hz⟩
  · exact ⟨Root.Program.range1185 z hz,Root.Program.range1309 z hz⟩
  · exact ⟨Root.Program.range1185 z hz,Root.Program.range1196 z hz⟩
  · exact ⟨Root.Program.range1150 z hz,Root.Program.range26 z hz⟩

end DiskCovering.N23.Candidate.GeometryBounds
