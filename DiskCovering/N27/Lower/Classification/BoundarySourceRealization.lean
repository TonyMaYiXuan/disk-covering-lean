module

public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
public import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization

@[expose] public section

/-! The common physical source consumer for N27 boundary diagrams.
All source vertices use one map from the same 27 labels to actual sites.
A source face is realized as an actual clique (possibly with repeated
labels); the common-cell theorem supplies its single physical witness.
The only source-specific input is the finite map check, not an energy or
geometric hypothesis. The continuous deficit domain comes from C. -/
namespace DiskCovering.N27.Lower.Classification.BoundarySourceRealization
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Residual Residual.SourceGraphMap DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi

def label (v : ℕ) : Fin 27 := ⟨v%27,Nat.mod_lt _ (by decide)⟩
def ownerLabel {b : ℕ} (i : Fin b) : Fin 27 := label i.val

def source (d : DiskCovering.N27.Lower.Residual.Data) : Finset (Finset ℕ) :=
  d.geometry.faces.toFinset.image List.toFinset

def graph {b k : ℕ} (r : DiskCovering.N27.Lower.Exact.BoundaryCycleRelabel b k) (d : DiskCovering.N27.Lower.Residual.Data) :
    Residual.SourceGraphMap.Graph b 27 where
  owner := fun i => ![ownerLabel (r.owner.symm (r.frame.anchor i)),
    ownerLabel (r.owner.symm (finRotate b (r.frame.anchor i)))]
  adjacency := fun a c => decide (∃ f ∈ d.geometry.faces,a.val∈f ∧ c.val∈f)

def mapping (d : DiskCovering.N27.Lower.Residual.Data) : Residual.SourceGraphMap.Map 27 where
  center := label
  image := fun f j =>
    let row := d.geometry.faces.getD f []
    label (row.getD j.val (row.getD 0 0))

/-- A target face family has a fixed physical owner enumeration. The
source's angular frame may differ, for example by a balanced-cycle
symmetry; the pure source map must check that same change of coordinates. -/
def faceGraph {b : ℕ} (owner : Fin b ≃ Fin b)
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data b) (faces : Finset (Finset ℕ)) :
    Residual.SourceGraphMap.Graph b 27 where
  owner := fun i => ![ownerLabel (owner.symm (frame.anchor i)),
    ownerLabel (owner.symm (finRotate b (frame.anchor i)))]
  adjacency := fun a c => decide (∃ f∈faces,a.val∈f ∧ c.val∈f)

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def FaceRealized (vertex : Fin 27 → Fin C.siteCount) (f : Finset ℕ) : Prop :=
  ∀ a b : Fin 27,a.val∈f → b.val∈f → Residual.SourceIncidence.Related C (vertex a) (vertex b)

def FacesRealized (vertex : Fin 27 → Fin C.siteCount) (F : Finset (Finset ℕ)) : Prop :=
  ∀ f∈F,FaceRealized C vertex f

theorem face_of_actual (vertex : Fin 27 → Fin C.siteCount) (F : Finset ℕ)
    (f : C.Face) (h : ∀ a : Fin 27,a.val∈F → vertex a∈f.val) :
    FaceRealized C vertex F := by
  intro a b ha hb
  by_cases he : vertex a=vertex b
  · exact Or.inl he
  · exact Or.inr (C.face_adjacency f (h a ha) (h b hb) he)

theorem face_of_pair (vertex : Fin 27 → Fin C.siteCount) (a b : Fin 27)
    (h : Residual.SourceIncidence.Related C (vertex a) (vertex b)) :
    FaceRealized C vertex {a.val,b.val} := by
  intro x y hx hy
  have hx' : x=a ∨ x=b := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff] using hx
  have hy' : y=a ∨ y=b := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact Residual.SourceIncidence.related_self C _
  · exact h
  · exact Residual.SourceIncidence.related_symm C h
  · exact Residual.SourceIncidence.related_self C _

variable {n k : ℕ} (hc : C.ownerCycle.count=n+1)

def facesRealization (owner : Fin (n+1) ≃ Fin (n+1))
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (faces : Finset (Finset ℕ))
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin (n+1),vertex (ownerLabel j)=Residual.CompetitorGeometry.owner C hc (owner j))
    (hf : FacesRealized C vertex faces) :
    Residual.SourceGraphMap.FramedRealization C hc frame (faceGraph owner frame faces) where
  vertex := vertex
  owner := by
    intro j
    constructor
    · change vertex (ownerLabel (owner.symm (frame.anchor j)))=_
      rw [ho,owner.apply_symm_apply]
    · change vertex (ownerLabel (owner.symm (finRotate (n+1) (frame.anchor j))))=_
      rw [ho,owner.apply_symm_apply,Residual.BoundaryGraphRealization.next_eq]
  adjacency := by
    intro a b hab
    obtain ⟨f,hfmem,ha,hb⟩ := of_decide_eq_true hab
    exact hf f hfmem a b ha hb

theorem faces_excluded (entry : Residual.GeneralOrdinaryPhysical.Entry (n+1))
    (henergy : entry.check (upperRadiusQ^2)=true)
    (owner : Fin (n+1) ≃ Fin (n+1))
    (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (hframe : frame.Valid)
    (faces : Finset (Finset ℕ)) (map : Residual.SourceGraphMap.Map 27)
    (hmap : map.check (faceGraph owner frame faces) entry.certificate.data=true)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin (n+1),vertex (ownerLabel j)=Residual.CompetitorGeometry.owner C hc (owner j))
    (hf : FacesRealized C vertex faces) : False := by
  let actual := facesRealization C hc owner frame faces vertex ho hf
  exact Residual.GeneralOrdinaryActual.excluded C hc entry henergy frame hframe
    (actual.incidence map entry.certificate.data hmap)

def realization (d : DiskCovering.N27.Lower.Residual.Data) (r : DiskCovering.N27.Lower.Exact.BoundaryCycleRelabel (n+1) k)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin (n+1),vertex (ownerLabel j)=Residual.CompetitorGeometry.owner C hc (r.owner j))
    (hf : FacesRealized C vertex (source d)) :
    Residual.SourceGraphMap.FramedRealization C hc r.frame (graph r d) where
  vertex := vertex
  owner := by
    intro j
    constructor
    · change vertex (ownerLabel (r.owner.symm (r.frame.anchor j)))=_
      rw [ho,r.owner.apply_symm_apply]
    · change vertex (ownerLabel (r.owner.symm (finRotate (n+1) (r.frame.anchor j))))=_
      rw [ho,r.owner.apply_symm_apply,Residual.BoundaryGraphRealization.next_eq]
  adjacency := by
    intro a b hab
    obtain ⟨f,hfmem,ha,hb⟩ := of_decide_eq_true hab
    apply hf f.toFinset
    · exact Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hfmem,rfl⟩
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb

theorem excluded (entry : Residual.GeneralOrdinaryPhysical.Entry (n+1))
    (henergy : entry.check (upperRadiusQ^2)=true)
    (r : DiskCovering.N27.Lower.Exact.BoundaryCycleRelabel (n+1) k)
    (hmap : (mapping entry.certificate.data).check (graph r entry.certificate.data)
      entry.certificate.data=true)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin (n+1),vertex (ownerLabel j)=Residual.CompetitorGeometry.owner C hc (r.owner j))
    (hf : FacesRealized C vertex (source entry.certificate.data)) : False := by
  let actual := realization C hc entry.certificate.data r vertex ho hf
  exact Residual.GeneralOrdinaryActual.excluded C hc entry henergy r.frame r.frame_valid
    (actual.incidence (mapping entry.certificate.data) entry.certificate.data hmap)


end
end DiskCovering.N27.Lower.Classification.BoundarySourceRealization
