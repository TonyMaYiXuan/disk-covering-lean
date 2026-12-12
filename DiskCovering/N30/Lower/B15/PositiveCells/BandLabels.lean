module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandExits
meta import DiskCovering.N30.Lower.B15.PositiveCells.BandExits

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.BandLabels
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows DiskCovering.N30.Lower.B15.PositiveCells.HighLabels

private theorem empty_core : ∀ i : Fin 176,(DiskCovering.N30.Lower.B15.Annulus.entry i).faces=[] := by native_decide

private theorem owner_range : ∀ i : Fin 15,15≤(left i).val ∧ (left i).val<30 ∧
    15≤(right i).val ∧ (right i).val<30 := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The center names, their boundary order, and the distinct positively
oriented original faces of a strip or a ring are its entire input. -/
structure Placement (r : Row) extends PlacementCore M r where
  originalFace : Fin (band r.word).length ↪ (original M).val.Face
  oriented : ∀ k,let t:=(band r.word)[k.val]
    let f:=originalFace k
    let a:=center t.1
    let b:=center t.2.1
    let c:=center t.2.2
    (if reversed then (b,a) else (a,b))∈directedEdges (positiveTriangle f) ∧
      c∈f.val ∧ c≠a ∧ c≠b

noncomputable section

variable {M} {r : Row} (P : Placement M r)

theorem cell_mem (k : Fin (band r.word).length) :
    let t:=(band r.word)[k.val]
    ∀ x∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices t,P.center x∈(P.originalFace k).val := by
  dsimp only
  let t:=(band r.word)[k.val]
  let f:=P.originalFace k
  obtain ⟨edge,hc,_,_⟩:=P.oriented k
  have ab : P.center t.1∈f.val ∧ P.center t.2.1∈f.val := by
    cases dir : P.reversed <;> simp only [dir,Bool.false_eq_true,ite_false,ite_true] at edge
    · obtain ⟨_,_,ha,hb,_⟩:=directed_edge_owners (original M).val.normalizedCover f edge
      exact ⟨ha,hb⟩
    · obtain ⟨_,_,hb,ha,_⟩:=directed_edge_owners (original M).val.normalizedCover f edge
      exact ⟨ha,hb⟩
  intro x hx
  change x∈[t.1,t.2.1,t.2.2] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ab.1
  · exact ab.2
  · exact hc

def unordered (empty : r.faces=[]) : DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.Placement M r where
  toPlacementCore:=P.toPlacementCore
  faces:=by
    intro t ht
    have ht' : t∈band r.word:=by simpa [triangles,inside,empty] using ht
    obtain ⟨k,hk⟩:=List.mem_iff_get.mp ht'
    exact ⟨P.originalFace k,hk ▸ cell_mem P k⟩

theorem tags (empty : r.faces=[]) (ok : certified r=true) : OwnerTags M (source (unordered P empty) ok) := by
  intro j
  let Q:=unordered P empty
  have range:=owner_range j
  have l : centerSlot r (left j)=true := by
    apply decide_eq_true;left;omega
  have h : centerSlot r (right j)=true := by
    apply decide_eq_true;left;omega
  have p:=P.owner j
  change (if P.reversed then name Q (right j)=_ ∧ name Q (left j)=_ else name Q (left j)=_ ∧ name Q (right j)=_)
  rw [center_name Q ok l,center_name Q ok h]
  cases dir : P.reversed <;> simp only [dir,Bool.false_eq_true,ite_false,ite_true] at p ⊢ <;>
    exact ⟨congrArg Name.site p.1,congrArg Name.site p.2⟩

def labelledBand (empty : r.faces=[]) (ok : certified r=true) : BandFaces M P.reversed (name (unordered P empty)) r.word where
  index:=P.originalFace
  labelled:=by
    intro k
    let t:=(band r.word)[k.val]
    have mem : t∈triangles r:=List.mem_append.mpr (Or.inl (List.getElem_mem _))
    have atCenter:= (labelled_rows r ok).1 t mem
    have cell (x : Site) (h : x∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices t) :=
      center_name (unordered P empty) ok (atCenter x h)
    obtain ⟨edges,hc,ca,cb⟩:=P.oriented k
    exact ⟨P.center t.1,P.center t.2.1,P.center t.2.2,cell _ (by simp [DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices,t]),
      cell _ (by simp [DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices,t]),cell _ (by simp [DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices,t]),hc,ca,cb,edges⟩

variable (M)

/-- Every priced B15 ring or strip with its original labels is excluded,
irrespective of the orientation, central filling or the presence of a low
degree star. It suffices to identify the actual band in the original disk. -/
theorem placement_excluded (hB : M.diagram.B=15) (hN : M.count≤30)
    {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w) (i : Fin 176) :
    ¬Nonempty (Placement M (DiskCovering.N30.Lower.B15.Annulus.entry i)) := by
  rintro ⟨P⟩
  exact actual_annulus_excluded M hB hN H i (source (unordered P (empty_core i)) (annulus_labels i))
    (tags P (empty_core i) (annulus_labels i)) (labelledBand P (empty_core i) (annulus_labels i))

end
end DiskCovering.N30.Lower.B15.PositiveCells.BandLabels
