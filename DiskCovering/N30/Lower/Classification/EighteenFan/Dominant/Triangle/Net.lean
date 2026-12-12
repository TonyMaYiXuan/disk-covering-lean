module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.Basic (length vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B17Profile.SevenArc.SeventeenProfile B17Profile.SeventeenProfile B17Profile.Path.SeventeenProfile B16Profile.SixteenProfile.Rim
open scoped Classical BigOperators

def paint (a b : ℕ) (i : I) : Fin 3:=if i.val<a then 0 else if i.val<a+b then 1 else 2
def port (a b : ℕ) (j : Fin 3) : I:=Fin.ofNat 9 (if j=0 then a else if j=1 then a+b else 0)
def face (a b : ℕ) (j : Fin 13) (k : Fin 3) : Fin 12:=
  if h:j.val<9 then
    let i : I:=⟨j.val,h⟩
    if k=0 then DiskCovering.N30.Lower.Classification.ThreeFan.shell i else if k=1 then DiskCovering.N30.Lower.Classification.ThreeFan.shell (finRotate 9 i) else DiskCovering.N30.Lower.Classification.ThreeFan.deep (paint a b i)
  else if h:j.val<12 then
    let t : Fin 3:=⟨j.val-9,by omega⟩
    if k=0 then DiskCovering.N30.Lower.Classification.ThreeFan.deep t else if k=1 then DiskCovering.N30.Lower.Classification.ThreeFan.deep (finRotate 3 t) else DiskCovering.N30.Lower.Classification.ThreeFan.shell (port a b t)
  else DiskCovering.N30.Lower.Classification.ThreeFan.deep k
abbrev edges (a b : ℕ) : Net := DiskCovering.N30.Lower.Classification.EighteenFan.Bands.faceWires (face a b)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9)
structure Marking (a b : ℕ) where
  base : Fin P.size
  site : Fin 3→Fin M.diagram.m
  rim : ∀i : I,(P.insideFace (DiskCovering.N30.Lower.Classification.TwoFanTours.index hk base i)).val={DiskCovering.N30.Lower.Classification.TwoFanTours.vertex P hk base i,
    DiskCovering.N30.Lower.Classification.TwoFanTours.vertex P hk base (finRotate 9 i),site (paint a b i)}
  junction : ∀j : Fin 3,∃f : M.diagram.Face,
    f.val={site j,site (finRotate 3 j),DiskCovering.N30.Lower.Classification.TwoFanTours.vertex P hk base (port a b j)}
  center : ∃f : M.diagram.Face,f.val={site 0,site 1,site 2}
  site_injective : Function.Injective site
  site_deep : ∀ j, site j ∈ deepSites M.diagram.center

variable {M P hk} {a b : ℕ} (T : Marking M P hk a b)
def siteAt (v : Fin 12) : Fin M.diagram.m :=
  if h:v.val<9 then DiskCovering.N30.Lower.Classification.TwoFanTours.vertex P hk T.base ⟨v.val,h⟩ else T.site ⟨v.val-9,by omega⟩
theorem shellAt (i : I) : siteAt T (DiskCovering.N30.Lower.Classification.ThreeFan.shell i)=DiskCovering.N30.Lower.Classification.TwoFanTours.vertex P hk T.base i:=by
  simp [siteAt,DiskCovering.N30.Lower.Classification.ThreeFan.shell,i.isLt]
theorem deepAt (j : Fin 3) : siteAt T (DiskCovering.N30.Lower.Classification.ThreeFan.deep j)=T.site j:=by simp [siteAt,DiskCovering.N30.Lower.Classification.ThreeFan.deep]

theorem contains (j : Fin 13) : ∃f : M.diagram.Face,∀k,siteAt T (face a b j k)∈f.val:=by
  by_cases h:j.val<9
  · let i : I:=⟨j.val,h⟩
    refine ⟨P.insideFace (DiskCovering.N30.Lower.Classification.TwoFanTours.index hk T.base i),?_⟩
    intro k;rw [T.rim]
    fin_cases k <;> simp [face,h,i,shellAt,deepAt]
  by_cases h':j.val<12
  · let i : Fin 3:=⟨j.val-9,by omega⟩
    obtain ⟨f,lab⟩:=T.junction i
    refine ⟨f,?_⟩
    intro k;rw [lab];fin_cases k <;> simp [face,h,h',i,shellAt,deepAt]
  · obtain ⟨f,lab⟩:=T.center
    refine ⟨f,?_⟩
    intro k;rw [lab];fin_cases k <;> simp [face,h,h',deepAt]

theorem realized (F : Frame M P hk T.base) :
    ∃z : Fin 34→Point,(∀i,z (Fin.castAdd 25 i)=vsmul ((TwoFan.Prices.Radial.L:ℝ)+F.t i)
      (boundaryPoint (base i+deviation F.g i))) ∧
      ∀e,length (vsub (z ((edges a b e).1)) (z ((edges a b e).2)))≤1:=by
  exact DiskCovering.N30.Lower.Classification.EighteenFan.Bands.realize_faces (M:=M) (P:=P) (hk:=hk) T.base (siteAt T) (shellAt T) (contains T) F

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle
