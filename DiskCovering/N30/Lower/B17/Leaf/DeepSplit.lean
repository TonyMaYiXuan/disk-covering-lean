module

public import DiskCovering.N30.Lower.Classification.OriginalShape
public import DiskCovering.N30.Lower.B16.Individual.StarPayments

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaf
open B16.Individual.Classification DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry B16.TwoFiveStars
open B16.Individual.StarPayments Classification.B16.Individual.StarPayments
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def core := faces M.diagram.center (originalBlock M.root)
def shells := (core M).filter fun f=>f.val⊆shellSites M.diagram.center
def mixedTwo (x y : Fin M.diagram.m) := B16.StarFaceGeometry.star M.diagram.center x ∩ B16.StarFaceGeometry.star M.diagram.center y

private theorem credit_floor {d : ℕ} (four : 4≤d) (ne : d≠6) : 207≤credit d := by
  by_cases large : 10≤d
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' large
    change 207≤(if 10≤v+10 then 2356 else 0)
    rw [ite_eq_left (by omega)]
    decide
  · interval_cases d <;> norm_num [credit] at *

private theorem deep_in {x : Fin M.diagram.m} (hm : M.diagram.m≤30) (hb : M.diagram.B=17)
    (dx : x∈deepSites M.diagram.center) : x∈originalBlock M.root := by
  have low:=M.block_size
  exact Classification.PhysicalRim.deep_in_block M.diagram M.root (by omega) dx

theorem star_in_core {x : Fin M.diagram.m} (hm : M.diagram.m≤30) (hb : M.diagram.B=17)
    (dx : x∈deepSites M.diagram.center) : B16.StarFaceGeometry.star M.diagram.center x⊆core M :=
  contained M.diagram M.root ⟨deep_in M hm hb dx,(Finset.mem_sdiff.mp dx).2⟩

/-- An exterior selection retains the entire actual deep star in its complement.
The tax is uniform over all original degrees other than six. -/
theorem complement_credit (hm : M.diagram.m≤30) (hb : M.diagram.B=17) {x : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (ne : (neighbors M.diagram.center x).card≠6)
    (F : Finset M.diagram.Face) (outside : Disjoint F (core M)) :
    0.207≤∑ f∈Finset.univ\F,tax M.diagram.rho f := by
  let D:=M.diagram
  have inside:=mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1
  have min:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points x inside
  have floor:=credit_floor min ne
  have floor' : (207:ℝ)≤(credit (neighbors D.center x).card:ℝ):=by exact_mod_cast floor
  have billed:=star_credit D inside
  have inc : B16.StarFaceGeometry.star D.center x⊆Finset.univ\F:=by
    intro f hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun mem=>Finset.disjoint_left.mp outside mem (star_in_core M hm hb dx hf)⟩
  have more:=Finset.sum_le_sum_of_subset_of_nonneg (f:=tax D.rho) inc
    (fun f _ _=>tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)
  linarith only [billed,more,floor']

theorem core_credit (hm : M.diagram.m≤30) (hb : M.diagram.B=17) {x : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (ne : (neighbors M.diagram.center x).card≠6) :
    0.207≤∑ f∈core M,tax M.diagram.rho f := by
  have out:=complement_credit M hm hb dx ne (core M)ᶜ disjoint_compl_left
  have cancel : Finset.univ\(core M)ᶜ=core M:=by ext f;simp
  rwa [cancel] at out

/-- With both true deep sites six-valent, the number of shell-only core faces is
exactly the number of faces on the deep pair, whether the deep edge exists or not. -/
theorem six_account (P : Data M.diagram.center (originalBlock M.root)) (shape : Classification.OriginalShape.Shape M P)
    (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=10) {x y : Fin M.diagram.m}
    (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (dx : (neighbors M.diagram.center x).card=6) (dy : (neighbors M.diagram.center y).card=6) :
    (core M).card=12 ∧ (shells M).card=(mixedTwo M x y).card ∧
    ((VoronoiAdjacent M.diagram.center x y ∧ (shells M).card=2) ∨
      (¬VoronoiAdjacent M.diagram.center x y ∧ shells M=∅)) := by
  let D:=M.diagram
  let X:=B16.StarFaceGeometry.star D.center x
  let Y:=B16.StarFaceGeometry.star D.center y
  have xd : x∈deepSites D.center:=by rw [deep];simp
  have yd : y∈deepSites D.center:=by rw [deep];simp
  have xd':=mem_interiorSites.mp (Finset.mem_sdiff.mp xd).1
  have yd':=mem_interiorSites.mp (Finset.mem_sdiff.mp yd).1
  have xsize : X.card=6:=(star_card D.normalizedCover xd').trans dx
  have ysize : Y.card=6:=(star_card D.normalizedCover yd').trans dy
  have partition:=shape.partition
  rw [size,deep,Finset.card_pair xy] at partition
  have faces:=shape.faces
  rw [←B16.Individual.RimFlux.count_eq D] at faces
  have twelve : (core M).card=12:=by change (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock M.root)).card=12;omega
  have subset : X∪Y⊆core M:=Finset.union_subset (star_in_core M hm hb xd) (star_in_core M hm hb yd)
  have pure : shells M=core M\(X∪Y):=by
    ext f
    simp only [shells,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union,not_or]
    constructor
    · rintro ⟨inside,sh⟩
      exact ⟨inside,fun hx=>(Finset.mem_sdiff.mp xd).2 (sh ((mem_star f x).mp hx)),
        fun hy=>(Finset.mem_sdiff.mp yd).2 (sh ((mem_star f y).mp hy))⟩
    · rintro ⟨hc,nx,ny⟩
      refine ⟨hc,fun v hv=>?_⟩
      by_contra no
      have inQ:= (Finset.mem_filter.mp hc).2 hv
      have dep:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root inQ,no⟩
      change v∈deepSites D.center at dep
      rw [deep,Finset.mem_insert,Finset.mem_singleton] at dep
      rcases dep with rfl|rfl
      · exact nx ((mem_star f _).mpr hv)
      · exact ny ((mem_star f _).mpr hv)
  have num:=Finset.card_sdiff_add_card_eq_card subset
  have union:=Finset.card_union_add_card_inter X Y
  have equal : (shells M).card=(X∩Y).card:=by rw [pure];omega
  refine ⟨twelve,equal,?_⟩
  by_cases edge : VoronoiAdjacent D.center x y
  · left
    have pair : X∩Y=Finset.univ.filter (fun f : D.Face=>x∈f.val ∧ y∈f.val):=by
      ext f;simp [X,Y,mem_star]
    exact ⟨edge,equal.trans (by rw [pair];exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover xd' edge)⟩
  · right
    have empty : X∩Y=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨fx,fy⟩:=Finset.mem_inter.mp hf
      exact edge (Classification.NineShellEars.face_adjacent D f xy ((mem_star f _).mp fx) ((mem_star f _).mp fy))
    exact ⟨edge,Finset.card_eq_zero.mp (by rw [equal,empty,Finset.card_empty])⟩

end
end DiskCovering.N30.Lower.B17.Leaf
