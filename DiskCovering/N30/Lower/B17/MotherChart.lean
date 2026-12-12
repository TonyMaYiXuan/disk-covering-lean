module

public import DiskCovering.N30.Lower.B17.Mothers.Registry
public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepExit
public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen
public import DiskCovering.N30.Lower.B17.Shape
public import DiskCovering.N30.Lower.B17.Leaf.DeepSplit
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace DiskCovering.N30.Lower.B17.MotherChart
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.B17.Mothers
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites) (hm : M.diagram.m=30)

def ownerRole (i : Fin 30) : Role :=
  let y:=i.cast hm.symm
  if y∈unitBoundaryCells M.diagram.center then .owner else
  if y∈shellSites M.diagram.center then .shell else .deep

def encode (f : M.diagram.Face) : Face :=
  ⟨(f.labels 0).cast hm,(f.labels 1).cast hm,(f.labels 2).cast hm⟩

theorem encode_injective : Function.Injective (encode M hm) := by
  intro f g h
  have a : f.labels 0=g.labels 0:=Fin.ext (congrArg (fun t : Face=>t.a.val) h)
  have b : f.labels 1=g.labels 1:=Fin.ext (congrArg (fun t : Face=>t.b.val) h)
  have c : f.labels 2=g.labels 2:=Fin.ext (congrArg (fun t : Face=>t.c.val) h)
  apply Subtype.ext;ext q
  rw [f.mem_iff_labels,g.mem_iff_labels,a,b,c]

def enumeration := List.ofFn (Fintype.equivFin M.diagram.Face).symm

def original : Marking :=
  ⟨ownerRole M hm,(enumeration M).map (encode M hm),List.ofFn (B18.Planar.B18Actual.RunGeometry.steps M P whole)⟩

private theorem univ_faces : (enumeration M).toFinset=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro f;apply List.mem_toFinset.mpr
  apply List.mem_ofFn.mpr
  exact ⟨_,(Fintype.equivFin M.diagram.Face).symm_apply_apply f⟩

private theorem count (b : M.diagram.Face→Bool) :
    ((enumeration M).filter b).length=(Finset.univ.filter (fun f=>b f=true)).card:=by
  have nodup : (enumeration M).Nodup:=List.nodup_ofFn_ofInjective (Fintype.equivFin M.diagram.Face).symm.injective
  have h:=nodup.card_eq_countP (P:=fun f=>b f=true)
  simpa only [univ_faces,List.countP_eq_length_filter,Bool.decide_eq_true] using h.symm

private theorem pure (T : Finset (Fin M.diagram.m)) (k : Role)
    (same : ∀v : Fin M.diagram.m,ownerRole M hm (v.cast hm)=k ↔ v∈T)
    (f : M.diagram.Face) :
    (encode M hm f).pureRole k (ownerRole M hm)=true ↔ f.val⊆T:=by
  simp only [Mothers.Face.pureRole,encode,decide_eq_true_eq,same]
  constructor
  · rintro ⟨a,b,c⟩ v h
    rcases (f.mem_iff_labels v).mp h with rfl|rfl|rfl <;> assumption
  · intro h;exact ⟨h (f.labels_mem 0),h (f.labels_mem 1),h (f.labels_mem 2)⟩

theorem original_ears : (original M P whole hm).ears=ears M.diagram := by
  let D:=M.diagram
  let kind (f : D.Face):=(encode M hm f).pureRole .owner (ownerRole M hm)
  have one (v : Fin D.m) : ownerRole M hm (v.cast hm)=.owner ↔ v∈unitBoundaryCells D.center:=by
    by_cases b : v∈unitBoundaryCells D.center
    · simp [ownerRole,D,b]
    · by_cases s : v∈shellSites D.center <;> simp [ownerRole,D,b,s]
  have fibers : (Finset.univ.filter (fun f=>kind f=true))=layer D (Q D) 0:=by
    ext f;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (pure M hm _ .owner one f).trans (pure_iff D f)
  change (((enumeration M).map (encode M hm)).filter _).length=_
  rw [List.filter_map,List.length_map]
  exact (count M kind).trans (congrArg Finset.card fibers)

def capFaces := Finset.univ.filter (fun f : M.diagram.Face=>f.val⊆shellSites M.diagram.center)

theorem original_caps : (original M P whole hm).caps=(capFaces M).card:=by
  let D:=M.diagram
  let kind (f : D.Face):=(encode M hm f).pureRole .shell (ownerRole M hm)
  have one (v : Fin D.m) : ownerRole M hm (v.cast hm)=.shell ↔ v∈shellSites D.center:=by
    have inner (h : v∈shellSites D.center) : v∉unitBoundaryCells D.center:=
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_filter.mp h).1
    by_cases b : v∈unitBoundaryCells D.center
    · simp [ownerRole,D,b,show v∉shellSites M.diagram.center from fun h=>inner h b]
    · by_cases s : v∈shellSites D.center <;> simp [ownerRole,D,s,b]
  have fibers : (Finset.univ.filter (fun f=>kind f=true))=capFaces M:=by
    ext f;simp only [capFaces,Finset.mem_filter,Finset.mem_univ,true_and]
    exact pure M hm _ .shell one f
  change (((enumeration M).map (encode M hm)).filter _).length=_
  rw [List.filter_map,List.length_map]
  exact (count M kind).trans (congrArg Finset.card fibers)

end
end DiskCovering.N30.Lower.B17.MotherChart

namespace DiskCovering.N30.Lower.B17.MotherChart
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
private theorem actual_count {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (Q : Finset (Fin D.m)) :
    (faces D.center Q).card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card := by
  have he : (faces D.center Q).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q := by
    ext v
    constructor
    · intro hv
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro hv
      obtain ⟨hf,hsub⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_image.mpr ⟨⟨v,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩,rfl⟩
  rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]

end DiskCovering.N30.Lower.B17.MotherChart

namespace DiskCovering.N30.Lower.B17.MotherChart
open DiskCovering.N30.Lower.B17.Mothers
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=M.diagram.interiorSites)

include whole in
theorem eleven_caps (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=11)
    (shape : Classification.OriginalShape.Shape M P) : (capFaces M).card≤6:=by
  have empty : Classification.ShortCaps.annex M=∅:=by simp [Classification.ShortCaps.annex,whole]
  have total:=shape.total
  rw [hb,hk,empty,Finset.card_empty] at total
  have dt : (deepSites M.diagram.center).card=2:=by omega
  obtain ⟨x,y,xy,q⟩:=Finset.card_eq_two.mp dt
  have xd : x∈deepSites M.diagram.center:=by rw [q];simp
  have yd : y∈deepSites M.diagram.center:=by rw [q];simp
  have xi:=(Finset.mem_sdiff.mp xd).1;have yi:=(Finset.mem_sdiff.mp yd).1
  let X:=B16.StarFaceGeometry.star M.diagram.center x;let Y:=B16.StarFaceGeometry.star M.diagram.center y
  have xc : X.card=(neighbors M.diagram.center x).card:=star_card M.diagram.normalizedCover (mem_interiorSites.mp xi)
  have yc : Y.card=(neighbors M.diagram.center y).card:=star_card M.diagram.normalizedCover (mem_interiorSites.mp yi)
  have xl:=interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points x (mem_interiorSites.mp xi)
  have yl:=interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points y (mem_interiorSites.mp yi)
  have many : 7≤(X∪Y).card:=by
    by_cases dis : Disjoint X Y
    · rw [Finset.card_union_of_disjoint dis];omega
    have overlap : (X∩Y).card=2:=common_count M.diagram.normalizedCover (mem_interiorSites.mp xi) xy dis
    have adj : VoronoiAdjacent M.diagram.center x y:=by
      obtain ⟨f,hx,hy⟩:=Finset.not_disjoint_iff.mp dis
      exact Classification.NineShellEars.face_adjacent M.diagram f xy ((mem_star _ _).mp hx) ((mem_star _ _).mp hy)
    have sum:=Finset.card_union_add_card_inter X Y
    by_contra! small
    exact Classification.Quadrilateral.no_adjacent_four M xi yi (by omega) (by omega) adj
  let F:=DiskCovering.N30.Lower.B17.Leaf.core M
  have nd (f : M.diagram.Face) (m : f∈capFaces M) := (Finset.mem_filter.mp m).2
  have caps : capFaces M⊆F:=by
    intro f h;apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro v vf;rw [whole]
    exact (Finset.mem_filter.mp (nd f h vf)).1
  have union : X∪Y⊆F:=Finset.union_subset (DiskCovering.N30.Lower.B17.Leaf.star_in_core M hm.le hb xd) (DiskCovering.N30.Lower.B17.Leaf.star_in_core M hm.le hb yd)
  have dis : Disjoint (capFaces M) (X∪Y):=by
    apply Finset.disjoint_left.mpr;intro f cf hit
    rcases Finset.mem_union.mp hit with left|right
    · exact (Finset.mem_sdiff.mp xd).2 (nd f cf ((mem_star _ _).mp left))
    · exact (Finset.mem_sdiff.mp yd).2 (nd f cf ((mem_star _ _).mp right))
  have bound:=Finset.card_le_card (Finset.union_subset caps union)
  rw [Finset.card_union_of_disjoint dis] at bound
  have faces:=shape.faces
  rw [←actual_count M.diagram] at faces
  change F.card+P.size+2=2*(originalBlock M.root).card at faces
  have size:=shape.partition
  rw [hk,dt] at size
  omega

end
end DiskCovering.N30.Lower.B17.MotherChart

namespace DiskCovering.N30.Lower.B17.MotherChart
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.B17.Mothers DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical BigOperators

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root = M.diagram.interiorSites)

/-- The marked port on an original word is a single port of the real run, even with empty runs. -/
theorem marks (few : ears M.diagram ≤ 1) :
    (ears M.diagram = 0 ∧ ∀ a : Port M P whole, jump M P whole a.1 a.2 = 1) ∨
    (ears M.diagram = 1 ∧ ∃ b : Port M P whole, ∀ a : Port M P whole,
      jump M P whole a.1 a.2 = if a = b then 2 else 1) := by
  let A := B18.Planar.B18Actual.RunGeometry.marked M P whole
  have count := B18.Planar.B18Actual.RunGeometry.ear_count M P whole few
  change A.card = ears M.diagram at count
  have tag (a : Port M P whole) :
      jump M P whole a.1 a.2 = if a ∈ A then 2 else 1 := by
    rcases jump_shape M P whole few a.1 a.2 with ⟨one,_,_⟩ | ⟨two,_,_⟩ <;>
      simp [A,B18.Planar.B18Actual.RunGeometry.marked, *]
  by_cases zero : ears M.diagram = 0
  · have empty : A = ∅ := Finset.card_eq_zero.mp (count.trans zero)
    exact Or.inl ⟨zero,fun a => by simpa [empty] using tag a⟩
  · have one : ears M.diagram = 1 := by omega
    obtain ⟨b,set⟩ := Finset.card_eq_one.mp (count.trans one)
    exact Or.inr ⟨one,b,fun a => by simpa [set] using tag a⟩

/-- The branch index, the span and the number of caps are taken from this very list
of forty-one distinct Voronoi faces and its shell word. -/
theorem physical (hm : M.diagram.m = 30) (hb : M.diagram.B = 17)
    (small : P.size = 10 ∨ P.size = 11) (shape : Classification.OriginalShape.Shape M P) :
    let m := original M P whole hm
    m.triangles.length = 41 ∧ m.triangles.Nodup ∧
    m.word.length = P.size ∧ m.word.sum = 17 ∧ m.span ≤ 3 ∧
    m.ears = ears M.diagram ∧ m.ears ≤ 1 ∧ m.caps = (capFaces M).card ∧
    (P.size = 11 → m.caps ≤ 6) ∧
    Applies P.size m.ears m.span m.caps (primary P.size m.ears m.span m.caps) := by
  let m := original M P whole hm
  have faceCount := (diagram_faces M.diagram).2
  have realCount : Fintype.card M.diagram.Face = M.diagram.faces.card := Fintype.card_coe _
  have count : m.triangles.length = 41 := by
    change ((enumeration M).map (encode M hm)).length = 41
    rw [List.length_map,enumeration,List.length_ofFn]
    omega
  have distinct : m.triangles.Nodup := List.Nodup.map (encode_injective M hm)
    (List.nodup_ofFn_ofInjective (Fintype.equivFin M.diagram.Face).symm.injective)
  have blocks := mixed_span_seventeen M.diagram hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have total : m.word.sum = 17 := by
    change (List.ofFn (B18.Planar.B18Actual.RunGeometry.steps M P whole)).sum = 17
    rw [List.sum_ofFn]
    have t:=(runs_of_span M P whole blocks).total
    rw [hb] at t
    exact (Finset.sum_congr rfl fun i _ => B18.Planar.B18Actual.RunGeometry.sum_steps M P whole i).trans t
  have each (l : List ℕ) (k : ℕ) (hk : k ≤ 3) (h : ∀ i ∈ l,i ≤ 3) : l.foldl max k ≤ 3 := by
    induction l generalizing k with
    | nil => exact hk
    | cons a l ih =>
      exact ih _ (max_le hk (h a (by simp))) (fun i hi => h i (List.mem_cons_of_mem _ hi))
  have narrow : m.span ≤ 3 := by
    apply each _ _ (by decide)
    intro k hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    exact Rings.FourStep.steps_le_three M P whole hm hb i
  have ear := original_ears M P whole hm
  have caps := original_caps M P whole hm
  have few : m.ears ≤ 1 := by
    rw [show m.ears = ears M.diagram from ear]
    exact small.elim (fun h => Ears.Two.TwoEarsTen.at_most_one M P hm hb h whole shape)
      (fun h => Ears.Two.DoubleEars.eleven_no_two M P whole hm hb h shape)
  have limit (hk : P.size = 11) : m.caps ≤ 6 := by
    rw [show m.caps = (capFaces M).card from caps]
    exact eleven_caps M P whole hm hb hk shape
  exact ⟨count,distinct,List.length_ofFn,total,narrow,ear,few,caps,limit,
    primary_applies P.size m.ears m.span m.caps small (few.trans (by norm_num))
      (narrow.trans (by norm_num)) (fun h _ _ => limit h)⟩
end DiskCovering.N30.Lower.B17.MotherChart
