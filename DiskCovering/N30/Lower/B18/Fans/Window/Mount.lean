module

public import DiskCovering.N30.Lower.B18.Fans.Window.Book
public import DiskCovering.N30.Lower.B18.Planar.OriginalAngle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount
open Root (upperRadius)
open Geometry.Basic (sqNorm)
open Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanArc Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.OwnerRealizations Classification.OwnerWindows

/-- The local fan indices belong to the same original mesh. Pins increase
counterclockwise; their lifts may cross either boundary of a chosen turn. -/
structure Network (b : Nat) [NeZero b] (edges : List (Nat × Nat)) where
  point : Nat → Point
  disk (i : Nat) : sqNorm (point i)≤1
  phase : ℤ → ℝ
  pin (j : ℤ) : point (j%b).toNat=boundaryPoint (phase j)
  gaps (j : ℤ) : 0≤phase (j+1)-phase j ∧ phase (j+1)-phase j≤(maxTurn:ℝ)
  rods (u v : Nat) (mem : (u,v)∈edges) : sqDist (point u) (point v)≤upperRadius^2
  ties (u v w : Nat) (a : (u,v)∈edges) (c : (u,w)∈edges) :
    sqDist (point u) (point v)=sqDist (point u) (point w)

structure Mount where
  slots : Array Nat
  base : Int
  back : Bool

def Mount.index (m : Mount) (j : Nat) := if m.back then m.base-j else m.base+j
def Mount.image (m : Mount) (i : Nat) := m.slots.getD (atNode i).val 0
def Mount.pin (b : Nat) (m : Mount) (i : Nat) := decide (m.image i=(m.index i%b).toNat)
def range (r : Row) (i j : Nat) (s : Sector) := decide (i≤j ∧ j≤r.span ∧
  s.lo≤max 0 (r.lo-((r.span-(j-i):Nat):ℚ)*maxTurn) ∧ min r.hi (((j-i:Nat):ℚ)*maxTurn)≤s.hi)

def represents (n : Nat) (G : List (Nat×Nat)) (m : Mount) (r : Row) (c : Charge) :=
  match c with
  | .rod i j _=>decide ((m.image i,m.image j)∈G ∨ (m.image j,m.image i)∈G)
  | .tie i j k _=>decide ((m.image i,m.image j)∈G ∧ (m.image i,m.image k)∈G)
  | .unit i _=>m.pin n i
  | .sector i j s _=>m.pin n i && m.pin n j && range r i j s

def attached (n : Nat) (G : List (Nat×Nat)) (m : Mount) (r : Row) :=
  m.pin n 0 && m.pin n r.span && r.charges.all (represents n G m r)

noncomputable section
variable {b : Nat} [NeZero b] {G : List (Nat × Nat)}

def angle (T : Network b G) (m : Mount) (j : Nat) :=
  if m.back then -T.phase (m.index j) else T.phase (m.index j)

def point (T : Network b G) (m : Mount) (i : DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanArc.Node) :=
  Planar.B18Actual.OriginalAngle.mirror m.back (T.point (m.slots.getD i.val 0))

theorem tied {n : Nat} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {u v w : Classification.OwnerRealizations.Node D} (h : Incident D u v) (k : Incident D u w) :
    sqDist u.point v.point=sqDist u.point w.point := by
  cases h <;> cases k <;> first | rfl | exact D.boundary.switch_equidistant _ |
    exact (D.boundary.switch_equidistant _).symm | exact D.witness_equal_distance _ ‹_› ‹_›

theorem label (T : Network b G) (m : Mount) (i : Nat) (id : m.pin b i=true) :
    point T m (atNode i)=boundaryPoint (angle T m i) := by
  have h : m.image i=(m.index i%b).toNat:=of_decide_eq_true id
  change Planar.B18Actual.OriginalAngle.mirror m.back (T.point (m.image i))=_
  rw [h,T.pin]
  cases back : m.back <;> simp [angle,Planar.B18Actual.OriginalAngle.mirror,boundaryPoint,back,Real.cos_neg,Real.sin_neg]

private theorem next (T : Network b G) (m : Mount) (i : Nat) :
    0≤angle T m (i+1)-angle T m i ∧ angle T m (i+1)-angle T m i≤(maxTurn:ℝ) := by
  cases h : m.back
  · have g:=T.gaps (m.base+i)
    simpa [angle,Mount.index,h,add_assoc] using g
  · have g:=T.gaps (m.base-(i+1))
    rw [show m.base-((i:ℤ)+1)+1=m.base-i by omega] at g
    simp only [angle,Mount.index,h,ite_true,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [g.1],by linarith only [g.2]⟩

theorem between (T : Network b G) (m : Mount) (i j : Nat) (ordered : i≤j) :
    0≤angle T m j-angle T m i ∧ angle T m j-angle T m i≤(j-i:Nat)*(maxTurn:ℝ) := by
  induction j,ordered using Nat.le_induction with
  | base=>simp
  | succ k h ih=>
    have g:=next T m k
    rw [show k+1-i=k-i+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨by linarith only [g.1,ih.1],by linarith only [g.2,ih.2]⟩

theorem upper (T : Network b G) (m : Mount) (r : Row) (member : r∈book) (fit : attached b G m r=true)
    (ceiling : angle T m r.span-angle T m 0≤(r.hi:ℝ)) : angle T m r.span-angle T m 0≤(r.lo:ℝ) := by
  by_contra! large
  obtain ⟨endpoints,charges⟩:=Bool.and_eq_true_iff.mp fit
  obtain ⟨first,last⟩:=Bool.and_eq_true_iff.mp endpoints
  apply r.excludes (checked r member) (point T m) (angle T m) _ (label T m _ first) (label T m _ last) large.le ceiling
  intro c used
  have physical:=List.all_eq_true.mp charges _ used
  cases c with
  | rod i j w=>
    change sqDist (Planar.B18Actual.OriginalAngle.mirror _ _) (Planar.B18Actual.OriginalAngle.mirror _ _)≤_
    rw [Planar.B18Actual.OriginalAngle.mirror_dist]
    rcases of_decide_eq_true physical with forward|reverse
    · exact T.rods _ _ forward
    · have zero : sqDist (T.point (m.image i)) (T.point (m.image j))=sqDist (T.point (m.image j)) (T.point (m.image i)):=by
        dsimp [sqDist];ring
      exact zero.trans_le (T.rods _ _ reverse)
  | tie i j k w=>
    obtain ⟨a,b⟩:=of_decide_eq_true physical
    change sqDist (Planar.B18Actual.OriginalAngle.mirror _ _) (Planar.B18Actual.OriginalAngle.mirror _ _)=sqDist (Planar.B18Actual.OriginalAngle.mirror _ _) (Planar.B18Actual.OriginalAngle.mirror _ _)
    rw [Planar.B18Actual.OriginalAngle.mirror_dist,Planar.B18Actual.OriginalAngle.mirror_dist]
    exact T.ties _ _ _ a b
  | unit i w=>
    exact (congrArg sqNorm (label T m i physical)).trans (boundaryPoint_sqNorm _)
  | sector i j s w=>
    obtain ⟨pins,sector⟩:=Bool.and_eq_true_iff.mp physical
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp pins
    obtain ⟨ij,jh,lo,hi⟩:=of_decide_eq_true sector
    have left:=between T m 0 i (Nat.zero_le _)
    have right:=between T m j r.span jh
    have localB:=between T m i j ij
    have count : (r.span-(j-i):Nat)=(r.span-j)+i:=by omega
    have small : (s.lo:ℝ)≤max 0 ((r.lo:ℝ)-((r.span-(j-i):Nat):ℝ)*maxTurn):=by exact_mod_cast lo
    have big : min (r.hi:ℝ) (((j-i:Nat):ℝ)*maxTurn)≤(s.hi:ℝ):=by exact_mod_cast hi
    rw [count,Nat.cast_add,add_mul] at small
    simp only [Nat.sub_zero] at left
    exact ⟨label T m _ a,label T m _ b,small.trans (max_le localB.1 (by linarith only [left.2,right.2,large])),
      (le_min (by linarith only [left.1,right.1,ceiling]) localB.2).trans big⟩

end
end DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount
