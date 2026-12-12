module

public import DiskCovering.N29.Lower.B17.K10.Single.Degree
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalMetric
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset word)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open scoped Classical

/-- An edge claimed by a marked word must occur in an actual one of its 39 faces. -/
def edge (w : Central.Classification.SeventeenCentral.SourceRods.Word) (a b : Fin 29) :=
  decide (a≠b) && (List.finRange 39).any (fun j=>decide (a∈Central.Classification.SeventeenCentral.SourceRods.row w j ∧ b∈Central.Classification.SeventeenCentral.SourceRods.row w j))

def clique (w : Central.Classification.SeventeenCentral.SourceRods.Word) (a b c t : Fin 29) :=
  decide (edge w a b=true ∧ edge w a c=true ∧ edge w a t=true ∧
    edge w b c=true ∧ edge w b t=true ∧ edge w c t=true)

/-- The selected owner and all three shell sites are labels in the same original diagram. -/
def tip (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Fin 10) :=
  let s := (w.ear.val+j.val)%10
  let o := Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (Central.Classification.SeventeenCentral.SourceRods.read w j.val)
  clique w (Central.Classification.SeventeenCentral.SourceRods.shellAt (s+9)) (Central.Classification.SeventeenCentral.SourceRods.shellAt s) (Central.Classification.SeventeenCentral.SourceRods.shellAt (s+1)) o

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {w : Central.Classification.SeventeenCentral.SourceRods.Word}

theorem no_clique (G : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D w) (a b c t : Fin 29) : clique w a b c t=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨ab,ac,at',bc,bt,ct⟩:=of_decide_eq_true h
  obtain ⟨_,_,_,v,_,norm,_,real,_⟩:=D.incidences.recurs 1 zero_lt_one
  have graph {i k : Fin 29} (hit : edge w i k=true) : VoronoiAdjacent v (G.label i) (G.label k) := by
    obtain ⟨ne,rows⟩:=Bool.and_eq_true_iff.mp hit
    obtain ⟨j,_,pair⟩:=List.any_eq_true.mp rows
    obtain ⟨left,right⟩:=of_decide_eq_true pair
    let face : VoronoiFace v:=⟨(Central.Classification.SeventeenCentral.SourceRods.row w j).map G.label,real.symm ▸ G.faces j⟩
    exact ⟨G.label.injective.ne (of_decide_eq_true ne),face.witness,
      face.witness_mem norm.normalized.no_three_collinear _ (Finset.mem_map_of_mem _ left),
      face.witness_mem norm.normalized.no_three_collinear _ (Finset.mem_map_of_mem _ right)⟩
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent norm.normalized norm.privatePoints
    (graph ab) (graph ac) (graph at') (graph bc) (graph bt) (graph ct)

structure Geometry (w : Central.Classification.SeventeenCentral.SourceRods.Word) : Prop where
  no_tip : ∀ j,tip w j=false
  no_named : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named w=false
  no_outer : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank=false
  angular : Nonempty (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.Realization w)

theorem drawn (G : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D w) (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn G) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) : Geometry w :=
  ⟨fun _=>no_clique G _ _ _ _,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_named P.winds M.covering.1 cap P.bounds,
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.graph_closed _ _ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.verified P.winds M.covering.1 cap P.disk P.bounds,
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.realized P.winds M.covering.1 cap P.disk P.bounds⟩

variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
    Geometry (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) := by
  let b:=oriented C.cumulative p
  obtain ⟨H,_,_,G,⟨P⟩⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.physical C M cap E ok p agrees
  have minimum : CappedMinimum 29 n r (centers b d) := by
    cases side:b with
    | false=>exact M
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  exact drawn G P minimum cap

/-- The marked physical chart preserves both the complete raw face rows and all owner labels. -/
theorem labeled (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
    ∃ z : Fin 29 ↪ Fin n,(∀ i,z i∈positiveOwners d ↔ i.val<17) ∧
      ∀ j : Fin 39,(Central.Classification.SeventeenCentral.SourceRods.row (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) j).map z∈D.labels.1 := by
  obtain ⟨H,original,_,Z,_⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.geometry C M cap E ok p agrees
  have owners : positiveOwners (centers (oriented C.cumulative p) d)=positiveOwners d:=by
    cases t:oriented C.cumulative p <;> simp [centers,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.positive]
  have atOrder:=Z.order.2.1
  rw [owners] at atOrder
  have rown (t : Fin 29) : Z.label t∈positiveOwners d ↔ t.val<17:=by
    rw [←atOrder]
    constructor
    · intro h
      obtain ⟨a,_,eq⟩:=Finset.mem_image.mp h
      have id := Z.label.injective eq
      change B17Unit22.SwitchMatrix.site a.val=t at id
      rw [←id]
      simp [B17Unit22.SwitchMatrix.site,Nat.mod_eq_of_lt (a.isLt.trans (by decide : 17<29))]
    · intro lo
      refine Finset.mem_image.mpr ⟨⟨t.val,lo⟩,Finset.mem_univ _,?_⟩
      apply Z.label.injective.eq_iff.mpr
      exact Fin.ext (Nat.mod_eq_of_lt t.isLt)
  exact ⟨Z.label,rown,fun k=>original ▸ Z.faces k⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
