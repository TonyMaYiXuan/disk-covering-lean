module

public import DiskCovering.N30.Lower.B18.Caps.Single.Exit
meta import DiskCovering.N30.Lower.B18.Caps.Single.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Frame
open DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap (core owner word)
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Circle (mirror)

open K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def move {n : ℕ} [NeZero n] (origin : Fin n) (flip : Bool) (i : Fin n) := if flip then origin-i else origin+i

def name (s : Fin 10) (rev : Bool) : Site → Site
  | .inr (.inl i)=>K10.B18Actual.TenOuter.shell (move s rev i)
  | u=>u

def original (m : Fin 5) (s : Fin 10) (rev : Bool) :=
  (core m).image (Finset.image (name s rev))

def system (m : Fin 5) (s : Fin 10) (rev : Bool) (a b : Fin 10) :=
  let w:=word a b
  (original m s rev ∪ Finset.univ.image (rimRow w)) ∪ Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows w i))

def fromRaw (s : Fin 10) (rev : Bool) (i : Fin 10) := if rev then s-i else i-s
def label (m : Fin 5) (s : Fin 10) (rev : Bool) (a b : Fin 10) :=
  DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Bank.code m (fromRaw s rev a) (fromRaw s rev b)
def slotFaces (m : Fin 5) (s : Fin 10) (rev : Bool) (a b : Fin 10) :=
  layout m (fromRaw s rev a) (fromRaw s rev b)

def totalFrame (s : Fin 10) (rev : Bool) (a b : Fin 10) (k : Nat) : K10.B18Actual.TenFaceMap.Frame :=
  let o:=Fin.ofNat 18 (DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap.prefix a b (s.val+if rev then 1 else 0))
  ⟨move o rev (gauge k).owner,move s rev (gauge k).rim,false⟩
def overall (r : Bool) (k : Nat) := xor r (back k)

/-- The shell origin and the first owner are changed together, with the two
reversals composed before the real price ever sees an original switch. -/
def all (m : Fin 5) (s : Fin 10) (r : Bool) (a b : Fin 10) :=
  let F:=system m s r a b
  if fromRaw s r a=1 ∧ fromRaw s r b=1 then
    decide ((F.filter (fun t=>K10.B18Actual.TenOuter.shell (move s r 1)∈t)).card≤3)
  else
    let k:=label m s r a b
    let fs:=slotFaces m s r a b
    K10.B18Actual.TenFaceMap.fits (totalFrame s r a b k) (if overall r k then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces fs else fs) F

theorem all_checked : ∀(m : Fin 5) (s : Fin 10) (r : Bool) (a b : Fin 10),all m s r a b=true := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (m : Fin 5) (s : Fin 10) (r : Bool) (center : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=original m s r)
    (zero : ears D=0) (small : ∀i,B15.PositiveCells.ShellFan.width M P whole i≤2) : False := by
  obtain ⟨a,b,w⟩:=original_word M P hk whole hb zero small
  have same : K10.B18Actual.TenFaceMap.source M P hk whole x y=system m s r a b:=by
    unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
    change (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ _) ∪ _=_
    rw [center,w]; rfl
  have catalog:=all_checked m s r a b
  unfold all at catalog
  by_cases bad : fromRaw s r a=1 ∧ fromRaw s r b=1
  · rw [ite_eq_left bad] at catalog
    exact small_star M P hk whole hb x y hm pair edge _ _ same (of_decide_eq_true catalog)
  · rw [ite_eq_right bad,←same] at catalog
    obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge _ _ catalog
    have checked:=pass m (fromRaw s r a) (fromRaw s r b) (by tauto)
    unfold check at checked
    obtain ⟨old,_⟩:=Bool.and_eq_true_iff.mp checked
    obtain ⟨bounds,rods⟩:=Bool.and_eq_true_iff.mp old
    let k:=label m s r a b
    have fee:=DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Bank.accepted (k%256) (of_decide_eq_true bounds)
    by_cases mirror : overall r k=true
    · have R : K9.Shell.B18Actual.NineSource.Table D hb (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces (slotFaces m s r a b)):=by
        simpa only [show overall r (label m s r a b)=true from mirror,ite_true] using T
      exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes_measurements (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.measurements R) M.diagram.radius_nonneg
        (M.diagram.rho_lt.trans radius_lt_upperRadius).le _ fee rods
    · have R : K9.Shell.B18Actual.NineSource.Table D hb (slotFaces m s r a b):=by
        simpa only [ite_eq_right (show overall r (label m s r a b)≠true from mirror)] using T
      exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes R _ fee rods

end
end DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Frame
