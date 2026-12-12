module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowSearch
public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepEarCeiling
public import DiskCovering.N30.Lower.B17.Rings.RingArea
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowSearch
meta import DiskCovering.N30.Lower.B17.DeepGeometry.DeepEarCeiling
meta import DiskCovering.N30.Lower.B17.Rings.RingArea

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenLowMount
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenContours Rings.RingMesh Rings.RingRows
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast

def motion (p : Frame) : Motion 10 := ⟨(p.val/12:ℕ),decide (p.val/6%2≠0)⟩
def cell (p : Frame) (v : Fin 13) := site (index p v.val)
def coreRow (f : Face) : Finset (Fin 13) := {(f.1:Fin 13),(f.2.1:Fin 13),(f.2.2:Fin 13)}
def source (m : Fin 1976) := ((faces (seed m)).map coreRow).toFinset

private theorem frame_laws : ∀p : Frame,
    (∀j : Rim,cell p (shellLabel j)=.inl ((motion p).site j)) ∧
    (Function.Bijective (cell p)) := by native_decide

private theorem source_bounds : ∀m : Fin 1976,(faces (seed m)).all
    (fun f=>decide (f.1<13 ∧ f.2.1<13 ∧ f.2.2<13))=true := by native_decide

theorem source_image (m : Fin 1976) (p : Frame) :
    (source m).image (Finset.image (cell p))=rows m p := by
  have rowEq (f : Face) (hf : f∈faces (seed m)) : (coreRow f).image (cell p)=named p f := by
    obtain ⟨a,b,c⟩:=of_decide_eq_true (List.all_eq_true.mp (source_bounds m) f hf)
    simp [coreRow,named,cell,Fin.val_natCast,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c]
  ext t
  simp only [source,rows,Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨u,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,(rowEq f hf).symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨coreRow f,⟨f,hf,rfl⟩,rowEq f hf⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def name (p : Frame) := label M P hk three ∘ cell p
theorem shellName (p : Frame) (j : Rim) : name M P hk three p (shellLabel j)=P.vertex (receiver hk (motion p) j) := by
  dsimp only [name,Function.comp_apply]
  rw [(frame_laws p).1]
  rfl

structure Installation (m : Fin 1976) (p : Frame) (w : Code 10) : Prop where
  graph : placed m p=raw M P hk three
  centerFaces : (source m).image (Finset.image (name M P hk three p))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D)
  word : Synchronized M P hk (motion p) whole w
  mesh : Mesh M P hk hb (motion p) w
  low : ∃v∈Q D,(neighbors M.diagram.center v).card≤5
  degree : ∀d : Deep,(placed m p).inner (.inr d)=(neighbors M.diagram.center (deep M three d)).card
  rimDegree : ∀i : Rim,(placed m p).inner (.inl ((motion p).site i))+widthAt w i+1=
      (neighbors M.diagram.center (name M P hk three p (shellLabel i))).card
  oneLimit : w.ear.isSome=true →
    (∀d : Deep,(placed m p).inner (.inr d)≤8) ∧
    ((deepSites M.diagram.center).filter fun z=>(neighbors M.diagram.center z).card=4).card≤1

include hm in
theorem physical (shape : Classification.OriginalShape.Shape M P) (few : ears D≤1) (low : ∃v∈Q D,(neighbors M.diagram.center v).card≤5) :
    ∃m : Fin 1976,∃p : Frame,∃w : Code 10,Installation M P hk three hb whole m p w := by
  obtain ⟨m,p,g,cf⟩:=DiskCovering.N30.Lower.B17.Whole.Ten.TenLowSearch.original M P hk three hm hb whole shape few
  obtain ⟨w,sync⟩:=Rings.RingMesh.physical M P hk (motion p) whole hm hb few
  have central : (source m).image (Finset.image (name M P hk three p))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D) := by
    rw [←cf,←source_image,Finset.image_image]
    apply Finset.image_congr
    intro t _
    simp only [Function.comp_apply,Finset.image_image,name]
  have d:=geometry M P hk three hm hb whole
  have deg (i : Deep) : (placed m p).inner (.inr i)=(neighbors M.diagram.center (deep M three i)).card:=by rw [g];exact d.1 i
  refine ⟨m,p,w,g,central,sync,Rings.RingMesh.mesh M P hk hb (motion p) whole sync few,low,deg,?_,?_⟩
  · intro i
    rw [g,shellName,sync.widths]
    exact d.2.1 ((motion p).site i)
  · intro marked
    have e:=sync.flag
    rw [marked] at e
    have one:ears D=1:=e.symm
    refine ⟨fun i=> (deg i).symm ▸ DeepGeometry.DeepEarCeiling.eight M P hm hb whole shape (Or.inl hk) one (low_mem M three i),?_⟩
    exact (DeepGeometry.DeepLimits.physical M P hm hb whole shape (Or.inl hk)).one_four one

theorem pays {m : Fin 1976} {p : Frame} {w : Code 10} (A : Installation M P hk three hb whole m p w)
    (q : Rings.RingArea.Packet) (paid : Rings.RingArea.accept q=true) (select : Fin 41→Row 10)
    (good : ∀i,(select i).good w (source m)=true)
    (same : ∀i j,q.cells i j=(select i).corners w j) : False :=
  Rings.RingArea.physical M P hk hb (motion p) (name M P hk three p) (source m) A.centerFaces
    (shellName M P hk three p) w A.mesh q paid select good same

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenLowMount
