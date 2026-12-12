module

public import DiskCovering.N30.Lower.B18.Caps.Force.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapForce (Price micro)
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Fans.Window.B18Actual.FanMount Fans.Window.B18Actual.FanClosure Exact.Root.IntegerDifferenceClosure

def Price.interval (p : Price) : Fans.Window.B18Actual.FanArc.Row := ⟨p.word,p.h,micro p.lo,micro p.hi,0,[]⟩
structure Use where
  number : Nat
  mount : Mount

def applies (G : List (Nat×Nat)) (M : Lenses.B18Actual.LensCells.Matrix) (u : Use) :=
  match book[u.number]? with
  | none=>M
  | some p=>if (Price.interval p).lo<before M u.mount (Price.interval p) ∧ before M u.mount (Price.interval p)≤(Price.interval p).hi ∧
      bound 18 G u.mount p=true then closeFrom 18 Fans.Window.B18Actual.FanClosure.unit (localEdge M u.mount (Price.interval p)) else M

def hints (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (origin : Nat) :=
  book.zipIdx.flatMap fun (p,j)=>(List.finRange 10).flatMap fun s=>[false,true].filterMap fun back=>
    if (List.range p.word.length).all (fun i=>
      let k:=if back then s-Fin.ofNat 10 i else s+Fin.ofNat 10 i
      r.steps.getD k.val 0==p.word.getD i 0) then
      some (⟨j,placement fs p r s back origin⟩ : Use) else none

def closed (fs : List (List Nat)) (cfg : List Fans.Window.B18Actual.FanClosure.Hint) (uses : List Use) :=
  uses.foldl (applies (K9.Shell.B18Actual.NineSource.wireRows fs)) (Fans.Window.B18Actual.FanClosure.sequence fs cfg)

def possible (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :=
  let M:=closed fs (Fans.B18Actual.FanChart.hintsAt fs r 0) (hints fs r 0)
  (List.finRange 18).all (fun i=>decide (0≤Fans.Window.B18Actual.FanClosure.get M i i))

noncomputable section
section
variable {n : Nat} {D : RadialStrictVoronoiCover n radius} {hb : D.B=18} {fs : List (List Nat)}
theorem valid (F : Lenses.B18Actual.LensWindows.Frame D.rho fs) (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (same : ∀i,N.phase i=lifted F.phase i) (cfg : List Fans.Window.B18Actual.FanClosure.Hint) (uses : List Use) :
    Valid F.phase (closed fs cfg uses) := by
  have next (M : Lenses.B18Actual.LensCells.Matrix) (ok : Valid F.phase M) (u : Use) : Valid F.phase (applies (K9.Shell.B18Actual.NineSource.wireRows fs) M u):=by
    cases looked : book[u.number]? with
    | none=>simpa [applies,looked] using ok
    | some p=>
      simp only [applies,looked]
      split
      next yes=>
        obtain ⟨_,ceiling,fit⟩:=yes
        exact Fans.Window.B18Actual.FanClosure.tighten F N same M ok u.mount (Price.interval p) ceiling
          (mounted N u.mount p (List.mem_of_getElem? looked) fit)
      next=>exact ok
  have steps (xs : List Use) (M : Lenses.B18Actual.LensCells.Matrix) (ok : Valid F.phase M) :
      Valid F.phase (xs.foldl (applies (K9.Shell.B18Actual.NineSource.wireRows fs)) M):=by
    induction xs generalizing M with
    | nil=>exact ok
    | cons h t ih=>exact ih _ (next M ok h)
  exact steps uses _ (Fans.Window.B18Actual.FanClosure.valid F N same cfg)

theorem at_table (T : K9.Shell.B18Actual.NineSource.Table D hb fs) (ring : Fans.B18Actual.FanChart.Ring) : possible fs ring=true := by
  obtain ⟨F,N,_,same⟩:=Fans.Window.B18Actual.FanMount.network T
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have keep:=valid F N same (Fans.B18Actual.FanChart.hintsAt fs ring 0) (hints fs ring 0) i i
  have n : (0:ℝ)≤(Fans.Window.B18Actual.FanClosure.get (closed fs (Fans.B18Actual.FanChart.hintsAt fs ring 0) (hints fs ring 0)) i i:ℝ):=by
    simpa only [sub_self,zero_mul] using keep
  exact_mod_cast n
end

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18)
local notation "W" => K10.B18Actual.TenOuter.originalWord M P hk whole

include whole hb in
theorem original (hm : M.diagram.m=30) (x y : Fin M.diagram.m) (pair : deepSites M.diagram.center={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) (few : ears D≤1) :
    ∃tag : Option (Nat×Nat),W=Fans.B18Actual.FanChart.word (Planar.B18Actual.MeasuredRing.measured W tag) ∧
      ((tag=none) ↔ ears D=0) ∧
      possible (Planar.Mesh.B18Actual.RawMesh.rows (K10.B18Actual.TenFaceMap.source M P hk whole x y)) (Planar.B18Actual.MeasuredRing.measured W tag)=true := by
  obtain ⟨tag,read,isEar,_⟩:=Planar.B18Actual.MeasuredRing.original M P hk whole few
  obtain ⟨T⟩:=Planar.Mesh.B18Actual.RawMesh.table M P hk whole hb x y hm pair edge
  exact ⟨tag,read,isEar,at_table T _⟩

end
end DiskCovering.N30.Lower.B18.Caps.Force.B18Actual.CapForce
