module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B17.K9.Payment
public import DiskCovering.N28.Lower.B17.FullAngle.Graphs

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.NineUnmarked.Angle
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Energy.Area.Network
open Classification.AnnularReading DiskCovering.N28.Lower.B17.FullAngle Geometry.Basic.OrthogonalPhase
open DiskCovering.Energy.Simplex.SignedCircleCertificate
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {r : Bool} {A : Frame d σ C}

private theorem negative (t : ℝ) : boundaryPoint (-t)=reflect (boundaryPoint t):=by
  simp [boundaryPoint,reflect]

/-- Angular coordinates accommodate either orientation of the original
seventeen physical switches, including the wraparound arc. -/
theorem ordered (O : Reading 17 C.count r) (hn : NormalizedCover d upperRadius)
    (z : DiskCovering.N28.Lower.B17.FullAngle.Vertex→Point) (anchor : ∀i,z (.anchor i)=reflected r (C.switch (O.edge i))) :
    ∃g u : Fin 17→ℝ,∃t,Ordered z g u t:=by
  let j:=O.edge
  let g (i : Fin 17):=(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if r then j i else C.next (j i))
  let source (i : Fin 17):=if r then -C.turns (j i).succ else C.turns (j i).succ
  let u (i : Fin 17):=∑k∈prefixSet i,g k
  have match_point (i : Fin 17) : z (.anchor i)=boundaryPoint (source i):=by
    rw [anchor]
    by_cases h : r = true <;> simp [source,reflected,h,j,negative,Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch]
  have next (i : Fin 17) : boundaryPoint (source i+g i)=boundaryPoint (source (finRotate _ i)):=by
    have st:=O.step i
    have st':=O.step (finRotate _ i)
    by_cases h : r = true
    · simp only [h,ite_true] at st'
      have b : C.next (O.map (finRotate _ (finRotate _ i)))=O.map (finRotate _ i):=((boundary_next_eq_finRotate C) _).trans st'
      have same:=C.switch_eq_next_start (O.map (finRotate _ (finRotate _ i)))
      rw [b] at same
      change boundaryPoint (C.turns (O.map (finRotate _ (finRotate _ i))).succ)=boundaryPoint (C.turns (O.map (finRotate _ i)).castSucc) at same
      have neg:=congrArg reflect same.symm
      simp only [←negative] at neg
      simp only [source,g,j,Classification.AnnularReading.Reading.edge,h,ite_true,DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare]
      convert neg using 1; congr 1; ring
    · simp only [h,Bool.false_eq_true,ite_false] at st
      have b : O.map (finRotate _ i)=C.next (O.map i):=st.trans ((boundary_next_eq_finRotate C) _).symm
      have same:=C.switch_eq_next_start (O.map i)
      change boundaryPoint (C.turns (O.map i).succ)=boundaryPoint (C.turns (C.next (O.map i)).castSucc) at same
      have move:=DiskCovering.N28.Lower.B17.FullAngle.point_add same ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (C.next (O.map i)))
      simp only [g,source,j,Classification.AnnularReading.Reading.edge,h,Bool.false_eq_true,ite_false,b,DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare] at ⊢
      simp only [DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare] at move
      convert move using 1; congr 1; ring
  have total : ∑i,g i=1:=by
    by_cases h : r = true
    · simp only [g,h,ite_true,j,Classification.AnnularReading.Reading.edge]
      exact (((finRotate 17).trans O.map).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
    · simp only [g,h,Bool.false_eq_true,ite_false,j,Classification.AnnularReading.Reading.edge,(boundary_next_eq_finRotate C)]
      exact ((O.map.trans (finRotate C.count)).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
  have at' (i : Fin 17) : boundaryPoint (source 0+u i)=boundaryPoint (source i):=by
    induction i using Fin.induction with
    | zero=>simp [u,prefixSet]
    | succ i ih=>
      have st : finRotate 17 i.castSucc=i.succ := by
        apply Fin.ext
        rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        exact Nat.mod_eq_of_lt i.succ.isLt
      have eq: u i.succ=u i.castSucc+g i.castSucc:=DiskCovering.N28.Lower.B17.FullAngle.prefix_next g i
      rw [eq,←add_assoc]
      exact (DiskCovering.N28.Lower.B17.FullAngle.point_add ih _).trans (st ▸ next i.castSucc)
  refine ⟨g,u,source 0,fun i=>((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) _).le,fun i=>?_,total,fun _=>rfl,fun i=>(match_point i).trans (at' i).symm⟩
  exact ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hn (by norm_num [upperRadius,upperRadiusQ]) hn.covering _).2.trans DiskCovering.N28.Lower.B17.FullAngle.physical_cap

theorem excludes (w : Graph) (hw : w∈graphs) (z : DiskCovering.N28.Lower.B17.FullAngle.Vertex→Point)
    (fits : RodsWithin w z upperRadius) {g u : I→ℝ} {t : ℝ} (ord : Ordered z g u t) : False:=by
  have ok:=List.all_eq_true.mp all_checked w hw
  obtain ⟨h,ht⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,hg⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨hc,h0,hb⟩:=coordinates ord
  have lower:=tree_sound w.tree ht hc h0 hb
  have response:=boundary_le hg z
  have ch (i j : I) : sqDist (z (.anchor i)) (z (.anchor j))=2*(1-Real.cos (2*Real.pi*(u j-u i))):=by
    rw [ord.point,ord.point,DiskCovering.Energy.Graph.BoundaryResponse.circle_chord];congr 3; ring
  have bound : chordCost w.conduct u≤energy w z:=by
    apply le_trans _ response;apply le_of_eq;apply Finset.sum_congr rfl;intro e _
    rw [ch];simp [weight,cw,datum,den,ROD];ring
  have eq : (cost w:ℝ)=budget w upperRadius:=by simp [cost,budget,rodWeight,ROD,upperRadius]
  rw [eq] at lower
  exact (not_lt_of_ge (bound.trans (energy_le fits))) lower

end
end DiskCovering.N28.Lower.B17.K9.NineUnmarked.Angle
