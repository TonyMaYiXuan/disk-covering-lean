module

public import DiskCovering.N30.Lower.B17.FourDeep.Degrees
public import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques
public import DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Four
meta import DiskCovering.N30.Lower.B17.FourDeep.Degrees
meta import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques
meta import DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
meta import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Four

@[expose] public section

namespace DiskCovering.N30.Lower.B17.NineReceivers
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints Classification.PhysicalRim
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Every original nine-shell receiver of a whole block has a genuine
SOO face. The two different original owners are consecutive in its actual
exterior star link, including when that link contains an owner cut chord. -/
theorem physical (hb : M.diagram.B=17) (size : P.size=9)
    (full : originalBlock M.root=M.diagram.interiorSites)
    (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) (i : Fin P.size) :
    0<width M P full i ∧ ∃ (f : M.diagram.Face) (a b : Fin M.diagram.B),a≠b ∧
      f.val={P.vertex i,M.diagram.boundary.owner a,M.diagram.boundary.owner b} := by
  let D:=M.diagram
  let T:=B15.PositiveCells.ShellFan.star M P full i
  have s0:=length_three M P full i
  change 3≤T.length at s0
  have inj : Function.Injective (index M P):=by
    intro j k eq
    apply OneDeep.MixedRim.nine_distinct M P hb size hw
    apply D.boundary.owner_injective
    rw [owner_id,owner_id]
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P _).symm.trans
      ((congrArg D.boundary.owner eq).trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P _))
  have pos : 0<width M P full i:=by
    by_contra bad
    have zero : width M P full i=0:=by omega
    have eq : index M P (previous P i)=index M P i:=by
      rw [←first_serial M P full i,←last_serial M P full i]
      exact congrArg (serial M P full i) (Fin.ext zero.symm)
    have repeatSite:=congrArg P.vertex (inj eq)
    have no:=P.consecutive_ne D.normalizedCover (previous P i)
    rw [next_previous] at no
    exact no repeatSite
  have sz : 4≤T.length:=by change 0<T.length-3 at pos;omega
  let a : Fin (T.length-2):=⟨0,by omega⟩
  let b : Fin (T.length-2):=⟨1,by omega⟩
  let j : Fin (T.length-1):=⟨1,by omega⟩
  have dis : atOwner M P full i a≠atOwner M P full i b:=by
    intro same
    have z:=congrArg Fin.val (T.vertex.injective same)
    change 0+1=1+1 at z
    omega
  refine ⟨pos,T.face j,serial M P full i a,serial M P full i b,?_,?_⟩
  · intro eq
    apply dis
    rw [←serial_eq M P full i a,←serial_eq M P full i b,eq]
  · have ea:=serial_eq M P full i a
    have eb:=serial_eq M P full i b
    rw [ea,eb,T.face_vertices]; rfl

/-- In the original four-deep graph, two occurrences of each deep edge are
offset by its genuine DDD faces.  The four deep degrees sum to at most 23. -/
theorem low_star (hm : M.diagram.m=30) (hb : M.diagram.B=17) (size : P.size=9)
    (full : originalBlock M.root=M.diagram.interiorSites) (S : Classification.OriginalShape.Shape M P)
    (four : (deepSites M.diagram.center).card=4) :
    ∃ z∈deepSites M.diagram.center,
      ((DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card=4 ∨
       (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card=5) ∧
      (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax M.diagram := by
  let D:=M.diagram
  let v:=(deepSites D.center).orderEmbOfFin four |>.toEmbedding
  have deep (i : Fin 4) : v i∈deepSites D.center:=(deepSites D.center).orderEmbOfFin_mem four i
  have freq:=B15.PositiveCells.FourCensus.ledger D v deep
  have faces:=S.faces
  have all:=owner_partition D
  have all':M.diagram.B+M.diagram.interiorSites.card=M.diagram.m:=all
  have whole' : originalBlock M.root=interiorSites M.diagram.center:=full
  have card : (originalBlock M.root).card=13:=by rw [full];omega
  have internal : (B15.PositiveCells.FourCensus.core D).card=15:=by
    unfold B15.PositiveCells.FourCensus.core
    dsimp only [D]
    rw [Classification.B17Profile.SeventeenProfile.core_card,←whole']
    omega
  have rules : ∀ b : Fin 6→Bool,
      B15.PositiveCells.FourCensus.edgeNumber b≤5 →
      2*B15.PositiveCells.FourCensus.edgeNumber b≤8+B15.PositiveCells.FourCensus.triangleNumber b:=by
    native_decide
  have ed : B15.PositiveCells.FourCensus.edgeNumber (B15.PositiveCells.FourCensus.graph D v)=
      (B15.PositiveCells.FourCensus.edges D v).card:=by
    simp only [B15.PositiveCells.FourCensus.edgeNumber,B15.PositiveCells.FourCensus.graph,
      decide_eq_true_eq,←Finset.card_filter];simp
  have e:=rules (B15.PositiveCells.FourCensus.graph D v) (ed.trans_le (B15.PositiveCells.FourCensus.at_most_five D v))
  rw [ed,B15.PositiveCells.FourCensus.triangle_count D v deep] at e
  have low : ∃ i : Fin 4,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (v i)).card≤5:=by
    by_contra! allHigh
    have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show 6≤(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (v i)).card from allHigh i)
    have fourHigh : 24≤∑ i,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (v i)).card:=by simpa using hi
    omega
  obtain ⟨i,upper⟩:=low
  have lower:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four D.normalizedCover D.prepared.private_points (v i)
    (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep i)).1)
  have deg : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (v i)).card=4 ∨
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (v i)).card=5:=by omega
  exact ⟨v i,deep i,deg,DiskCovering.N30.Lower.B17.FourDeep.patch D v deep internal i deg⟩

end
end DiskCovering.N30.Lower.B17.NineReceivers
