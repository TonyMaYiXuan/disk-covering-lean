module

public import DiskCovering.N25.Lower.B15.DoubleFan.TransportChecks
public import DiskCovering.N25.Lower.B15.DoubleFan.Central

@[expose] public section

/-! Send an arbitrary balanced two-fan source to its single checked response.
The owner and switch reflection differ by one, as forced by their incidence. -/

namespace DiskCovering.N25.Lower.B15.DoubleFan.Balanced

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

def index {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (a : Anchor) : Fin C.boundary.count :=
  Fin.cast hB.symm ⟨m.index a.val,m.index_lt _⟩

def HasOwner {ρ : ℝ} (C : Prepared25 ρ) (j : Fin C.boundary.count) (i : Fin C.m) : Prop :=
  i = C.boundary.owner j ∨ i = C.boundary.owner (C.boundary.next j)

/-- Specifies original faces and adjacent owners only, before reflection or
deep exchange and before choosing any certificate. -/
structure Diagram {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (s : Shell) (l : Width) where
  phase : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15
  site : Site ↪ Fin C.m
  owns : ∀ a, ∀ i ∈ pair a, HasOwner C (index C hB phase a) (site i)
  originalFaces : ∀ t ∈ faces s l, ∃ f : VoronoiFace C.center, ∀ i ∈ t, site i ∈ f.val

theorem original_source {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    {s : Shell} {l : Width} (P : Diagram C hB s l) : OriginalOccurs C hB := by
  classical
  let r := route s l
  let m := frame P.phase r.flip
  let sites := (siteEmbedding r.flip r.swap).trans P.site
  have hr := List.all_eq_true.mp TransportChecks.Block000.actual_check s (List.mem_finRange s)
  have hc := List.all_eq_true.mp hr l (List.mem_finRange l)
  have hrow (j : Fin 33) :
      (canonicalFace r.graph j).image (moveSite r.flip r.swap) ∈ faces s l :=
    of_decide_eq_true (List.all_eq_true.mp hc j (List.mem_finRange j))
  choose raw member using fun j : Fin 33 => P.originalFaces _ (hrow j)
  have hidx (a : Anchor) : index C hB m a = index C hB P.phase (moveAnchor r.flip a) :=
    Fin.ext (frame_index P.phase r.flip a)
  have transport (x y : SourceNode) (h : allowed r.graph x y = true) :
      (physicalLabels C hB m sites raw).Incidence (x,y) := by
    cases x with
    | center i => cases y <;> exact False.elim (Bool.noConfusion h)
    | anchor a =>
      cases y with
      | anchor b => exact False.elim (Bool.noConfusion h)
      | face j => exact False.elim (Bool.noConfusion h)
      | center i =>
        have hi : i∈pair a := of_decide_eq_true h
        change HasOwner C (index C hB m a) (P.site (moveSite r.flip r.swap i))
        rw [hidx]
        exact P.owns _ _ (pair_move _ _ a i hi)
    | face j =>
      cases y with
      | anchor b => exact False.elim (Bool.noConfusion h)
      | face f => exact False.elim (Bool.noConfusion h)
      | center i =>
        have hi : i∈canonicalFace r.graph j := of_decide_eq_true h
        exact member j _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  refine ⟨m,r.graph,sites,raw,?_⟩
  intro e
  have h := List.all_eq_true.mp canonical_rods r.graph (List.mem_finRange _)
  exact transport _ _ (List.all_eq_true.mp h e (List.mem_finRange _))

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    {s : Shell} {l : Width} (P : Diagram C hB s l) : False := by
  obtain ⟨m,k,sites,fs,inc⟩ := original_source P
  exact (fromOriginal C hB m k sites fs inc).impossible

end DiskCovering.N25.Lower.B15.DoubleFan.Balanced
