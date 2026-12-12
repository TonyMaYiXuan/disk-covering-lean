module

public import DiskCovering.N29.Lower.B16.WideWindow
public import DiskCovering.N29.Lower.B16.ShiftFirstData
public import DiskCovering.N29.Lower.B16.Leaf.Mirror
meta import DiskCovering.N29.Lower.B16.WideWindow
meta import DiskCovering.N29.Lower.B16.ShiftFirstData
meta import DiskCovering.N29.Lower.B16.Leaf.Mirror

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient dist_orient)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Shell := Fin 11
abbrev Site := Fin 27
abbrev Source := Fin 31
abbrev Node := Fin 74
structure Pose where
  first : Bool
  second : Bool
  start : Shell
  reverse : Bool
  deriving Fintype,DecidableEq

def Pose.flags (p : Pose) (h : Fin 2) : Bool := if h=0 then p.first else p.second

def switch (p : Pose) (j : Shell) : ℕ :=
  if j=moving.get 0 then (p.flags 0).toNat else if j=moving.get 1 then (p.flags 1).toNat else 0
def shifted (p : Pose) (j : Shell) := ref.get j+switch p j-switch p (j-1)
def rawWord (p : Pose) (i : Shell) := shifted p (if p.reverse then p.start-i else p.start+i)
def cut (p : Pose) : O := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (shifted p) p.start.val+(if p.reverse then shifted p p.start else 0):ℕ):O)
def oldShell (p : Pose) (j : Shell) := if p.reverse then p.start-j else j-p.start
def oldOwner (p : Pose) (j : O) := if p.reverse then cut p-j else j-cut p
def oldAnchor (p : Pose) (j : O) := if p.reverse then oldOwner p j-1 else oldOwner p j
def outer (j : O) : Site := ⟨j.val,by omega⟩
def inner (j : Shell) : Site := ⟨16+j.val,by omega⟩
def ptr (p : Pose) (i : Source) : Site :=
  if h : i.val<16 then outer (oldOwner p ⟨i.val,h⟩) else if k : i.val<27 then inner (oldShell p ⟨i.val-16,by omega⟩) else
    let h : Fin 2 := ⟨(i.val-27)/2,by omega⟩
    let a := moving.get h
    let b := (p.flags h).toNat
    if (i.val-27)%2=0 then outer (oldOwner p ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt ref.get a.val+ref.get a+b:ℕ):O))
    else inner (oldShell p (if p.flags h then a else a+1))
def triple {α : Type*} [DecidableEq α] (t : α×α×α) : Finset α := {t.1,t.2.1,t.2.2}
def rawFaces (g : Shell→ℕ) : Finset (Finset Site) :=
  Finset.univ.biUnion (fun j : Shell => (Finset.range (g j)).image (fun t =>
    let i : O := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+t:ℕ):O)
    ({outer i,outer (i+1),inner j}:Finset Site))) ∪
  Finset.univ.image (fun j : Shell =>
    let i : O := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+g j:ℕ):O)
    ({inner j,inner (j+1),outer i}:Finset Site))

def coord (q : O→Point) (c : Shell→Point) (k : Site) :=
  if h : k.val<16 then q ⟨k.val,h⟩ else c ⟨k.val-16,by omega⟩
theorem out_eq (q : O→Point) (c : Shell→Point) (i : O) : coord q c (outer i)=q i := by simp [coord,outer,i.isLt]
theorem in_eq (q : O→Point) (c : Shell→Point) (j : Shell) : coord q c (inner j)=c j := by simp [coord,inner]
theorem raw_paid {g : Shell→ℕ} {r : ℝ} (R : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) {t : Finset Site} (h : t∈rawFaces g) :
    ∃ w,∀ k∈t,sqDist w (coord R.outer R.inner k)≤r^2 := by
  rcases Finset.mem_union.mp h with rim|shell
  · obtain ⟨j,_,all⟩ := Finset.mem_biUnion.mp rim
    obtain ⟨k,b,rfl⟩ := Finset.mem_image.mp all
    obtain ⟨w,paid⟩ := R.rim j k (Finset.mem_range.mp b)
    refine ⟨w,fun i hi => ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp only [out_eq,in_eq] <;> apply paid <;> simp
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp shell
    obtain ⟨w,paid⟩ := R.shell j
    refine ⟨w,fun i hi => ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp only [out_eq,in_eq] <;> apply paid <;> simp

def anchorN (i : O) : Node := ⟨i.val,by omega⟩
def siteN (i : Source) : Node := ⟨16+i.val,by omega⟩
def faceN (i : Fin 27) : Node := ⟨47+i.val,by omega⟩
def vertex (t : Source×Source×Source) (l : Fin 3) := if l=0 then t.1 else if l=1 then t.2.1 else t.2.2
def oSite (i : O) : Source := ⟨i.val,by omega⟩
def sSite (j : Shell) : Source := ⟨16+j.val,by omega⟩
def ySite (h : Fin 2) : Source := ⟨27+2*h.val,by omega⟩
def zSite (h : Fin 2) : Source := ⟨28+2*h.val,by omega⟩
def after (h : Fin 2) : O := ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt ref.get (moving.get h).val+ref.get (moving.get h):ℕ):O)
def rod (e : Fin 113) : Node×Node :=
  if b : e.val<32 then
    let j : O := ⟨e.val/2,by omega⟩
    (anchorN j,siteN (oSite (if e.val%2=0 then j else j+1)))
  else
    let j : Fin 27 := ⟨(e.val-32)/3,by omega⟩
    let l : Fin 3 := ⟨(e.val-32)%3,by omega⟩
    (faceN j,siteN (vertex (face.get j) l))

set_option maxHeartbeats 0 in
theorem actual_faces : ∀ p : Pose,∀ j : Fin 27,(triple (face.get j)).image (ptr p)∈rawFaces (rawWord p) := by native_decide
set_option maxRecDepth 16384 in
theorem original_legs : ∀ j,leg.get j=rod j := by decide
set_option maxHeartbeats 0 in
theorem interfaces : ∀ p : Pose,∀ h : Fin 2,
    ptr p (ySite h)=ptr p (oSite (if p.flags h then after h+1 else after h)) ∧
    ptr p (zSite h)=ptr p (sSite (if p.flags h then moving.get h else moving.get h+1)) := by native_decide
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
