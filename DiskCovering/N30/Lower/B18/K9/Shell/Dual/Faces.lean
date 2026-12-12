module

public import DiskCovering.N30.Lower.B18.K9.Shell.Pairs.Fees
public import DiskCovering.N30.Lower.B18.K9.Shell.TripleFees

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Dual.B18Actual.NineDual
open Root (upperRadius)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry
open scoped BigOperators Classical

def junctionSlot (j : Fin 3) : Fin 13:=⟨9+j.val,by have h:=j.isLt;omega⟩

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} {a b : ℕ} (T : Marking M P hk a b)
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def inside (i : Fin 9) := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl (Fin.castLE (by decide : 9≤13) i))
def outside (i : Fin 9) := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inl i))
def support (i : Fin 9) := O D (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt T (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole (i.val+1)))
def sharedShell (i : Fin 9) := siteAt T (Classification.ThreeFan.shell i)

theorem original_pair (few : ears D≤1) (i : Fin 9) (q fee : ℚ) {n : ℕ}
    (checked : Pairs.B18Actual.NinePairPartition.acceptable Pairs.B18Actual.NinePair.cells q (-1/2) fee n true 1 1=true) :
    area (inside T whole i) upperRadius+(q:ℝ)*angleAt (T.site (paint a b i)) (inside T whole i)+
      (area (outside T whole i) upperRadius-(1/2:ℝ)*angleAt (support T whole i) (outside T whole i))≤fee := by
  let j:=finRotate 9 i
  let u:=sharedShell T i
  let v:=sharedShell T j
  let d:=T.site (paint a b i)
  let o:=support T whole i
  have central (k : Fin 3):=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.central_incident T whole (Fin.castLE (by decide : 9≤13) i) k
  have uf : u∈(inside T whole i).val:=by
    simpa [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,inside,sharedShell,u] using central 0
  have vf : v∈(inside T whole i).val:=by
    simpa [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,inside,sharedShell,v,j] using central 1
  have df : d∈(inside T whole i).val:=by
    simpa [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,inside,d,deepAt] using central 2
  have s : (outside T whole i).val={u,v,o}:=by
    have hsh : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = Classification.TwoFanTours.index hk T.base i := by
      simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
    rw [outside, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace, ←hsh]
    rw [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.rim_face T whole few]
    have hnext : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T (i.val + 1) = Classification.TwoFanTours.index hk T.base (finRotate 9 i) := by
      simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell, finRotate_apply]
      congr 1
    simp [u,v,j,o,sharedShell,support,shellAt,hsh,hnext,Classification.TwoFanTours.vertex]
  have du : d≠u:=by
    rw [show d=siteAt T (Classification.ThreeFan.deep (paint a b i)) by exact (deepAt T _).symm]
    intro e
    have h:=congrArg Fin.val (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T e)
    simp [Classification.ThreeFan.shell,Classification.ThreeFan.deep] at h; omega
  have dv : d≠v:=by
    rw [show d=siteAt T (Classification.ThreeFan.deep (paint a b i)) by exact (deepAt T _).symm]
    intro e
    have h:=congrArg Fin.val (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T e)
    have hj:=j.isLt; simp [Classification.ThreeFan.shell,Classification.ThreeFan.deep] at h; omega
  have ou (k : Fin 9) : o≠sharedShell T k:=fun same=>
    (mem_interiorSites.mp (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T (Classification.ThreeFan.shell k)))
      (by change sharedShell T k ∈ _; rw [←same]; exact M.diagram.boundary.owner_boundary _)
  have uv : u≠v:=by
    intro h
    have apart : i≠finRotate 9 i:=(by decide +kernel : ∀ x : Fin 9, x ≠ finRotate 9 x) i
    apply apart
    have hval := congrArg Fin.val (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T h)
    exact Fin.ext (by simpa [Classification.ThreeFan.shell, j, finRotate_apply] using hval)
  have raw:=Pairs.B18Actual.NinePairPartition.original (inside T whole i) (outside T whole i)
    df uf vf (show o∈(outside T whole i).val by rw [s];simp)
    (show u∈(outside T whole i).val by rw [s];simp)
    (show v∈(outside T whole i).val by rw [s];simp)
    du dv (ou i) (ou j) uv _ Pairs.B18Actual.NinePair.valid Pairs.B18Actual.NinePair.root q (-1/2) fee checked
  push_cast at raw
  linarith only [raw]

def junction (j : Fin 3) := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl (junctionSlot j))
def hub := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl 12)
def junctionLabel (j k : Fin 3) := siteAt T (Classification.EighteenFan.Dominant.Triangle.face a b (junctionSlot j) k)
def hubLabel (k : Fin 3) := siteAt T (Classification.EighteenFan.Dominant.Triangle.face a b 12 k)

theorem junction_vertices (j k : Fin 3) : junctionLabel T j k∈(junction T whole j).val :=
  DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.central_incident T whole (junctionSlot j) k

theorem hub_vertices (k : Fin 3) : hubLabel T k∈(hub T whole).val :=
  DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.central_incident T whole 12 k

theorem junction_injective (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (j : Fin 3) :
    Function.Injective (junctionLabel T j) := by
  have labels : ∀p∈([(2,3),(2,4),(3,3)] : List (Nat×Nat)),∀j : Fin 3,
      Function.Injective (Classification.EighteenFan.Dominant.Triangle.face p.1 p.2 (junctionSlot j)):=by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  exact (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T).comp (labels (a,b) shape j)

theorem hub_injective : Function.Injective (hubLabel T) := by
  intro u v same
  apply Fin.ext
  have e:=congrArg Fin.val (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T same)
  simp [Classification.EighteenFan.Dominant.Triangle.face,Classification.ThreeFan.deep] at e
  omega

end
end DiskCovering.N30.Lower.B18.K9.Shell.Dual.B18Actual.NineDual
