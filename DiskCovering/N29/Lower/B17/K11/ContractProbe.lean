module

public import DiskCovering.N29.Lower.B17.K11.JetContract
public import DiskCovering.N29.Lower.B17.K11.JetProbe
public import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.N29.Lower.B17.K11.JetProbe
meta import DiskCovering.N29.Lower.B17.K11.JetContract

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
def contractPath : List Nat := [7, 9, 0, 7, 9, 0, 6, 8, 2, 4, 0, 6, 9, 2, 4, 1, 8, 6]
def initialFace : FaceBox := ⟨⟨116329446909/68719476736,128806584602/68719476736⟩,⟨241291262689/68719476736,256840075092/68719476736⟩,⟨241291262689/68719476736,256840075092/68719476736⟩,⟨20856361189/68719476736,23463406337/68719476736⟩,⟨26070451486/68719476736,28677496635/68719476736⟩⟩
def keptLo : Vector ℤ 5 := #v[-22736,-32768,-32768,-32768,-32768]
def keptHi : Vector ℤ 5 := #v[32768,28085,2249,32768,32768]
def integerLo : Vector ℤ 5 := #v[118239399382,241291262689,241291262689,20856361189,26070451486]
def integerHi : Vector ℤ 5 := #v[128806584602,255729005017,249599257744,23463406337,28677496635]
def pointInput : Vector ℤ 5 := #v[125687300178,249065668890,245178465789,22811645050,26722212773]
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open DiskCovering.N29.Lower.Classification (empty_circle_identity)
open Geometry.Basic (PerturbationCurve circumcenter)
open Geometry.Rod (orient)
open Exact.Interval

def kept : Region := ⟨keptLo.map (fun n : ℤ => (n:ℚ)/res),keptHi.map (fun n : ℤ => (n:ℚ)/res)⟩
def finalFace := fromNormal initialFace kept
def pointBox := physicalBox (pointInput.map (fun i=>(i,i)))
noncomputable def pointVars : Vars :=
  let v (i : Fin 5) : ℝ := (pointInput.get i:ℝ)/(dyadic:ℝ)
  ⟨v 0,v 1,v 2,v 3,v 4⟩
def reducedSize (a b : FaceBox) : Bool := decide (∃ i : Fin 5,
  3*width ((boxes b).get i)<2*width ((boxes a).get i))
theorem saved : kept=contracted initialFace ∧ reducedSize initialFace finalFace=true ∧
    (boxes (physicalBox (contractPath.foldl cut (integerBox (root .ordinary false false))))).toList=(boxes initialFace).toList ∧
    insideBox pointBox finalFace=true ∧ insideBox pointBox initialFace=true := by native_decide
theorem retained {t : Vars} (hit : Inside initialFace t) (e : Edges t) : Inside finalFace t := by
  unfold finalFace;rw [saved.1];exact reduced hit e

theorem price_at_point : ∀ i : Fin 5,0<lower ((forms pointBox).get i) := by native_decide
theorem point_membership : Inside pointBox pointVars := by
  unfold Inside
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    simp only [pointBox,pointVars,physicalBox,Contains,Rat.cast_div,Rat.cast_intCast]
    with_unfolding_all exact ⟨le_rfl,le_rfl⟩

theorem physical_point : Edges pointVars ∧ Inside finalFace pointVars := by
  let t:=pointVars
  have pos (i : Fin 5) : 0<(rows t).get i := by
    have bound:=(abs_le.mp (reach (normalizes point_membership).1 (enclose point_membership i))).1
    have h : (0:ℝ)<((forms pointBox).get i).center-rad ((forms pointBox).get i) := by exact_mod_cast price_at_point i
    linarith only [bound,h]
  let A:=axial t;let B:=oldPoint t;let C:=newPoint t
  have sign : 0<orient A B C := pos 3
  have cor : 0<4*(orient A B C)^2-sqDist A B*sqDist A C*sqDist B C := pos 4
  obtain ⟨ab,ac⟩:=Geometry.Basic.PerturbationCurve.circum_equidistant A B C sign.ne'
  have id:=empty_circle_identity ab ac
  change 4*(orient A B C)^2*sqDist (circumcenter A B C) A=_ at id
  have cap : sqDist (circumcenter A B C) A≤1 := by
    by_contra! outside
    have h:=mul_lt_mul_of_pos_left outside (show 0<4*(orient A B C)^2 by positivity)
    linarith only [id,cor,h]
  have e : Edges t:=⟨sign.le,circumcenter A B C,ab,ac,cap⟩
  exact ⟨e,retained (subset_sound point_membership saved.2.2.2.2) e⟩

def intersectBox (a b : FaceBox) : FaceBox :=
  let s (i : Fin 5) : Bounds:=⟨max ((boxes a).get i).lo ((boxes b).get i).lo,min ((boxes a).get i).hi ((boxes b).get i).hi⟩
  ⟨s 0,s 1,s 2,s 3,s 4⟩
theorem intersects {a b : FaceBox} {t : Vars} (ha : Inside a t) (hb : Inside b t) : Inside (intersectBox a b) t := by
  have meet {A B : Bounds} {y : ℝ} (a : Contains A y) (b : Contains B y) : Contains ⟨max A.lo B.lo,min A.hi B.hi⟩ y :=
    by simpa only [Contains,Rat.cast_max,Rat.cast_min] using And.intro (max_le a.1 b.1) (le_min a.2 b.2)
  obtain ⟨h,a0,a1,u,v⟩:=ha;obtain ⟨H,A0,A1,U,V⟩:=hb
  exact ⟨meet h H,meet a0 A0,meet a1 A1,meet u U,meet v V⟩
def tight (b : FaceBox) := intersectBox b finalFace
def usesContraction (b : FaceBox) := insideBox b initialFace && reducedSize b (tight b)
theorem tight_original {b : FaceBox} {t : Vars} (h : Inside b t) (e : Edges t)
    (yes : usesContraction b=true) : Inside (tight b) t :=
  intersects h (retained (subset_sound h (Bool.and_eq_true_iff.mp yes).1) e)

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
