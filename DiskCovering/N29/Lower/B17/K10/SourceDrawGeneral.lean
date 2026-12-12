module

public import DiskCovering.N29.Lower.B17.Central.SourceRods
public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.N29.Lower.B17.Unit22Geometry
meta import DiskCovering.N29.Lower.B17.Central.SourceRods
meta import DiskCovering.N29.Lower.B17.Unit22Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.Classification (CappedMinimum Listed PhysicalDiagram Rim StrictArcFamily TurnBox cycleNext positiveOwners switchPoint)
open Geometry.Basic (length sqNorm unitDisk_iff vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Central.Classification.SeventeenCentral B17Unit22.SwitchMatrix Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open DiskCovering.N29.Lower.B17.B17Unit22 (assignment)
open Geometry.Rod.TwoLayerBoundaryCount (length_le_radius_of_sqDist_le)
open scoped Classical BigOperators
noncomputable section
theorem vertex_rod_card (fs : Fin 39→Finset (Fin 29)) (tri : ∀ j,(fs j).card=3) : (Central.Classification.SeventeenCentral.SourceRods.rods fs).card=151 := by
  let lines:=fun j : Fin 39=>(fs j).image (fun u=>(46+j.val,17+u.val))
  have tagged (j : Fin 39) {z : ℕ×ℕ} (mem : z∈lines j) : z.1=46+j.val:=by
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp mem;rfl
  have split : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 39))) lines:=by
    intro i _ j _ diff;apply Finset.disjoint_left.mpr;intro z a b
    exact diff (Fin.ext (by have x:=tagged i a;have y:=tagged j b;omega))
  have anchors : ∀ z∈Central.Classification.SeventeenCentral.SourceRods.anchors,z.1<17:=by
    intro z m;obtain ⟨i,inRange,row⟩:=Finset.mem_biUnion.mp m
    have hi:=Finset.mem_range.mp inRange
    rcases Finset.mem_insert.mp row with eq|single
    · rw [eq];exact hi
    · rw [Finset.mem_singleton.mp single];exact hi
  have separated : Disjoint Central.Classification.SeventeenCentral.SourceRods.anchors (Finset.univ.biUnion lines):=by
    apply Finset.disjoint_left.mpr;intro z a b;obtain ⟨i,_,hit⟩:=Finset.mem_biUnion.mp b
    have x:=anchors z a;have y:=tagged i hit;omega
  have number (i : Fin 39) : (lines i).card=3:=by
    have inj : Function.Injective (fun u : Fin 29=>(46+i.val,17+u.val)):=by
      intro a b eq;apply Fin.ext;have same:=congrArg Prod.snd eq;dsimp at same;omega
    exact (Finset.card_image_of_injective _ inj).trans (tri i)
  change (Central.Classification.SeventeenCentral.SourceRods.anchors∪Finset.univ.biUnion lines).card=151
  rw [Finset.card_union_of_disjoint separated,Finset.card_biUnion split]
  simp [number,show Central.Classification.SeventeenCentral.SourceRods.anchors.card=34 by native_decide]

namespace General
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {sheet : Central.Classification.SeventeenCentral.SourceRods.Word}

structure Layout (D : PhysicalDiagram d mark r) (sheet : Central.Classification.SeventeenCentral.SourceRods.Word) where
  label : Fin 29 ↪ Fin n
  turns : TurnBox 17
  order : Listed (positiveOwners d) D.labels.2 (rimOrder label)
  arcs : StrictArcFamily (rimOrder label) d turns
  faces : ∀ j : Fin 39,(Central.Classification.SeventeenCentral.SourceRods.row sheet j).map label∈D.labels.1

structure Drawn (T : Layout D sheet) where
  points : Nat→Point
  gaps : Fin 17→ℝ
  winds : PhysicalGaps points gaps
  sites : ∀ i : Fin 29,points (17+i.val)=d (T.label i)
  disk : ∀ j,sqNorm (points j)≤1
  count : (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (sheet))).card=151
  bounds : ∀ uv∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (sheet)),
    length (vsub (points uv.1) (points uv.2))≤r

theorem draw_using (T : Layout D sheet) (L : CappedMinimum 29 n r d) (f : Fin 39→Point)
    (inner : ∀ j,sqNorm (f j)≤1) (fit : ∀ j,∀ v∈Central.Classification.SeventeenCentral.SourceRods.row sheet j,length (vsub (f j) (d (T.label v)))≤r) :
    ∃ P : Drawn T,∀ j : Fin 39,P.points (46+j.val)=f j := by
  let rows:=Central.Classification.SeventeenCentral.SourceRods.row (sheet)
  have three (i : Fin 39) : (rows i).card=3:=by
    have h:=(D.incidences.faces _ (T.faces i)).1;simpa [Finset.card_map,rows] using h
  let q:=switchPoint T.turns;let c:=d∘T.label;let x:=assignment q c f
  have site_eq (i : Fin 29) : site i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have center (i : Fin 29) : x (17+i.val)=d (T.label i):=by
    rw [show x (17+i.val)=c (site i.val) from assigned_center _ _ _ _ i.isLt,site_eq];rfl
  refine ⟨⟨x,forward T.turns,from_original_arcs T.arcs c f,center,?_,vertex_rod_card rows three,?_⟩,fun j=>assigned_witness _ _ _ j⟩
  · intro j;dsimp only [x,assignment];split
    · exact (boundaryPoint_sqNorm _).le
    split
    · exact (unitDisk_iff _).mp (L.inside _)
    split
    · exact inner _
    · norm_num [sqNorm]
  · intro uv member;rcases Finset.mem_union.mp member with a|b
    · obtain ⟨j,range,one⟩:=Finset.mem_biUnion.mp a
      have hi:=Finset.mem_range.mp range;let i : Fin 17:=⟨j,hi⟩
      have first : x j=q i:=assigned_anchor _ _ _ i
      have next : (cycleNext i).val=(j+1)%17:=rfl
      have contacts:=T.arcs.closed_arcs.switch_cells i
      have pay₁:=length_le_radius_of_sqDist_le L.covering.1 (cell_distance_le L.covering contacts.1)
      have pay₂:=length_le_radius_of_sqDist_le L.covering.1 (cell_distance_le L.covering contacts.2)
      rcases Finset.mem_insert.mp one with eq|h
      · rw [eq];change length (vsub (x j) (x (17+j)))≤r;rw [first,show x (17+j)=c (site j) from assigned_center _ _ _ _ (by omega)]
        exact pay₁
      · have eq:=Finset.mem_singleton.mp h;rw [eq]
        change length (vsub (x j) (x (17+(j+1)%17)))≤r
        rw [first,show x (17+(j+1)%17)=c (site ((j+1)%17)) from assigned_center _ _ _ _ (by omega)]
        simpa only [rimOrder,next,q,c,Function.comp_apply] using pay₂
    · obtain ⟨j,_,line⟩:=Finset.mem_biUnion.mp b;obtain ⟨u,m,eq⟩:=Finset.mem_image.mp line
      rw [←eq];change length (vsub (x (46+j.val)) (x (17+u.val)))≤r
      rw [show x (46+j.val)=f j from assigned_witness _ _ _ _,center];exact fit j u m

theorem draw (T : Layout D sheet) (L : CappedMinimum 29 n r d) : Nonempty (Drawn T) := by
  let rows:=Central.Classification.SeventeenCentral.SourceRods.row (sheet)
  have witness (i : Fin 39) : ∃ z : Point,sqNorm z≤1 ∧ ∀ v∈rows i,length (vsub z (d (T.label v)))≤r:=by
    obtain ⟨z,inside,rods⟩:=D.face_rods L.covering (T.faces i)
    refine ⟨z,(unitDisk_iff z).mp inside,?_⟩;intro v m
    apply length_le_radius_of_sqDist_le L.covering.1
    exact (sqDist_swap z (d (T.label v))).trans_le (rods _ (Finset.mem_map.mpr ⟨v,m,rfl⟩)).1
  choose f inner fit using witness
  obtain ⟨P,_⟩:=draw_using T L f inner fit
  exact ⟨P⟩

end General
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
