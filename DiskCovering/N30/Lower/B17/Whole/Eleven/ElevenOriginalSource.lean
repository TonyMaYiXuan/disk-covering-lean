module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCaps

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource

open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section

/-- The original eleven-shell competitor supplies all 41 normalized face rows, a unique
marked ear or no ear, a low true vertex, and one of the 664 actual central models. -/
theorem physical {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=11)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) :
    ∃ (two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Placement) (w : Code),
      let C:=rebase P a
      p.model.val<664 ∧ Placed (g M C hk two) p ∧ Synchronized M C hk p whole w ∧
      Mesh M C hk hb p w ∧ DegreeRules p.model w ∧
      (∃u : Vertex,degree p.model w u≤5) ∧
      (DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows.rows p.model w).image
        (Finset.image (DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows.interpret M C hk hb two p))=
          (Finset.univ : Finset M.diagram.Face).image Subtype.val ∧
      Function.Injective (DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows.corners (m:=p.model) w) := by
  obtain ⟨two,a,p,w,place,core,sync,mesh⟩:=original_mesh M P hk hm hb whole S
  let C:=rebase P a
  have few:=Ears.Two.DoubleEars.eleven_no_two M P whole hm hb hk S
  have bound:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCaps.model_bound M C hk two hm hb whole p place few
  have exactRows:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows.original_rows M C hk hb two p whole sync mesh core few
  have realDeg:=physical_degree M C hk two p whole hm hb place w sync
  have names:Finset.univ.image (label M C hk two)=Q M.diagram:=all_sites M C hk two hm hb
  obtain ⟨v,hv,low⟩:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHigh.eleven_low M P hk hb hm whole S
  obtain ⟨j,_,vj⟩:=Finset.mem_image.mp (names.symm ▸ hv)
  let k:=p.vertices.symm j
  have eq:name M C hk two p k=v:=by
    change label M C hk two (p.vertices (p.vertices.symm j))=v
    rw [p.vertices.apply_symm_apply,vj]
  refine ⟨two,a,p,w,bound,place,sync,mesh,degree_rules M C hk two p whole hm hb place w sync,?_,exactRows⟩
  exact ⟨k,by rw [realDeg,eq];exact low⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
