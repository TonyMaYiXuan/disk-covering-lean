module

public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry188
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.B17Profile.ShellPorts
meta import DiskCovering.N30.Lower.Classification.B17Profile.ShellPorts
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
meta import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (kind)

/-- The slot and full degree determine the length of the actual inner
face path. The two possible internal positions for a chord to the marker
are distinguished when the shell star has three inner faces. -/
def shellKinds (w : List ℕ) (j d : ℕ) : List Kind :=
  let g := w[j]!
  let faces := d - (g + 2)
  if j = 4 ∨ faces = 0 ∨ (g = 0 ∧ faces < 2) then []
  else if d = 4 ∨ faces = 1 then [.plain]
  else if j = 3 ∨ j = 5 then [.adjacentEar, .adjacentNonEar]
  else [.disjointEar, .disjointNonEar, .chordFirst] ++
    (if faces = 3 then [.chordSecond] else [])

def Matches (c : Chart) (w : List ℕ) (j d : ℕ) (k : Kind) : Prop :=
  c.word = w ∧ c.slot = j ∧ c.degree = d ∧ c.kind = k

instance (c : Chart) (w : List ℕ) (j d : ℕ) (k : Kind) : Decidable (Matches c w j d k) := by
  unfold Matches
  infer_instance

/-- Across the five words only three word/slot pairs defer a shell
five-star to the simultaneous Euler count, all of them adjacent non-ears. -/
def Deferred (w : List ℕ) (j d : ℕ) (k : Kind) : Prop :=
  d = 5 ∧ k = .adjacentNonEar ∧
    ((w = [1,2,2,0,3,0,2,1,2,1,2] ∧ (j = 3 ∨ j = 5)) ∨
     (w = [1,2,1,1,3,0,2,1,2,1,2] ∧ j = 5))

instance (w : List ℕ) (j d : ℕ) (k : Kind) : Decidable (Deferred w j d k) := by
  unfold Deferred
  infer_instance

set_option maxRecDepth 100000 in
private theorem all_shells : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w => (List.range 11).all (fun j =>
    [4,5].all (fun d => (shellKinds w j d).all (fun k =>
      decide (Deferred w j d k) ||
        (List.finRange 125).any (fun i => decide (Matches (chartAt i.val) w j d k)))))) = true := by
  native_decide

theorem shell_row {w : List ℕ} (hw : w ∈ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords) {j d : ℕ}
    (hj : j < 11) (hd : d = 4 ∨ d = 5) {k : Kind} (hk : k ∈ shellKinds w j d) :
    Deferred w j d k ∨ ∃ i : Fin 125, Matches (chartAt i.val) w j d k := by
  have mem : d ∈ ([4,5] : List ℕ) := by rcases hd with rfl | rfl <;> decide
  have atW := List.all_eq_true.mp all_shells w hw
  have atJ := List.all_eq_true.mp atW j (List.mem_range.mpr hj)
  have atD := List.all_eq_true.mp atJ d mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp atD k hk) with deferred | found
  · exact Or.inl (of_decide_eq_true deferred)
  · obtain ⟨i, _, h⟩ := List.any_eq_true.mp found
    exact Or.inr ⟨i, of_decide_eq_true h⟩

def eulerKind (plus touch : Bool) : Kind :=
  if plus then (if touch then .eulerPlusTouch else .eulerPlus)
  else (if touch then .eulerMinusTouch else .eulerMinus)

private theorem all_equality : [false, true].all (fun plus => [false, true].all (fun touch =>
    (List.finRange 125).any (fun i => decide
      (Matches (chartAt i.val) [1,2,2,0,3,0,2,1,2,1,2] 4 8 (eulerKind plus touch))))) = true := by
  native_decide

theorem euler_row (plus touch : Bool) : ∃ i : Fin 125,
    Matches (chartAt i.val) [1,2,2,0,3,0,2,1,2,1,2] 4 8 (eulerKind plus touch) := by
  have atSide := List.all_eq_true.mp all_equality plus (by cases plus <;> decide)
  have atTouch := List.all_eq_true.mp atSide touch (by cases touch <;> decide)
  obtain ⟨i, _, h⟩ := List.any_eq_true.mp atTouch
  exact ⟨i, of_decide_eq_true h⟩

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Classification.TwoFanJunctions
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- Connectivity on the actual nonowner block follows from the short-side
capacity for sixteen owners. This holds for all three tight shell sizes. -/
theorem connected (hm : M.diagram.m = 30) (hb : M.diagram.B = 16) : DiskCovering.N30.Lower.B17.Base16.Separator.DeepConnected M := by
  apply DiskCovering.N30.Lower.B17.Base16.Separator.connected M (by omega) _ (DiskCovering.N30.Lower.B17.Base16.B16.Leaf.original_block M hb hm.le)
    ((by decide : 3 ≤ 11).trans M.block_size)
  intro i k C
  exact Classification.ThreeEdge.two_site_capacity M.diagram C hm.le (Or.inl hb) (M.diagram.rho_lt.trans radius_lt_upperRadius)

/-- Two adjacent deep sites, both of their original stars and every shell cap
in the fourteen-face central disk. -/
structure Pair (x y : Fin M.diagram.m) : Prop where
  distinct : x ≠ y
  allDeep : deepSites M.diagram.center = {x,y}
  adjacent : VoronoiAdjacent M.diagram.center x y
  commonFaces : (DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center x ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center y).card = 2
  degree_sum : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram x + DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram y + (shellTriangles M.diagram).card = 16
  cap_bound : (shellTriangles M.diagram).card ≤ 7

variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
private theorem census (hk : P.size = 12) {x y : Fin M.diagram.m} (ne : x ≠ y)
    (allDeep : deepSites M.diagram.center = {x,y}) (edge : VoronoiAdjacent M.diagram.center x y) : Pair M x y := by
  have deep := T.partition
  have dx : x ∈ deepSites M.diagram.center := by rw [allDeep]; simp
  have dy : y ∈ deepSites M.diagram.center := by rw [allDeep]; simp
  have shared : (DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center x ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center y).card = 2 := by
    have eq : DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center x ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center y =
        Finset.univ.filter (fun f : M.diagram.Face => x ∈ f.val ∧ y ∈ f.val) := by ext f; simp
    rw [eq]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card M.diagram.normalizedCover
      (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) edge
  have size := T.marked.shape.partition
  have count := T.marked.shape.faces
  rw [← DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq M.diagram] at count
  have fourteen : (faces M.diagram.center (interiorSites M.diagram.center)).card = 14 := by rw [← T.full]; omega
  have debit := DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.two_deep_balance M.diagram dx dy allDeep
  rw [shared, fourteen] at debit
  have sum : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram x + DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram y + (shellTriangles M.diagram).card = 16 := debit
  have xi := (Finset.mem_sdiff.mp dx).1
  have yi := (Finset.mem_sdiff.mp dy).1
  have xl : 4 ≤ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram x := interior_degree_at_least_four M.diagram.normalizedCover
    M.diagram.prepared.private_points x (mem_interiorSites.mp xi)
  have yl : 4 ≤ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram y := interior_degree_at_least_four M.diagram.normalizedCover
    M.diagram.prepared.private_points y (mem_interiorSites.mp yi)
  refine ⟨ne,allDeep,edge,shared,sum,?_⟩
  by_contra! many
  exact Classification.Quadrilateral.no_adjacent_four M xi yi
    (show DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram x = 4 by omega) (show DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram y = 4 by omega) edge

include T in
theorem pair (hm : M.diagram.m = 30) (hb : M.diagram.B = 16) (hk : P.size = 12) : ∃ x y, Pair M x y := by
  have deep := T.partition
  obtain ⟨x,y,ne,allDeep⟩ := Finset.card_eq_two.mp (show (deepSites M.diagram.center).card = 2 by omega)
  exact ⟨x,y,census M P T hk ne allDeep (DiskCovering.N30.Lower.B17.Base16.Separator.two_adjacent M (connected M hm hb) ne allDeep)⟩

include T in
/-- The shell vertices that are adjacent to neither deep site are counted
exactly by the pure shell triangles, including in disks with several caps. -/
private theorem inactive_eq (S : Spine M.diagram (originalBlock M.root)) (hk : P.size = 12)
    (H : Pair M S.x S.y) : (inactiveShell S).card = (shellTriangles M.diagram).card := by
  let X := neighbors M.diagram.center S.x
  let Y := neighbors M.diagram.center S.y
  let Q := originalBlock M.root
  have dx : S.x ∈ deepSites M.diagram.center := by rw [S.deep]; simp
  have dy : S.y ∈ deepSites M.diagram.center := by rw [S.deep]; simp
  have common : X ∩ Y = {S.z,S.w} := by
    ext v
    simp only [X,Y,Finset.mem_inter,mem_neighbors,Finset.mem_insert,Finset.mem_singleton]
    exact common_iff S v
  have both := Finset.card_union_add_card_inter X Y
  rw [common, Finset.card_pair S.zw] at both
  have deep : deepSites M.diagram.center ⊆ X ∪ Y := by
    intro p hp
    rw [S.deep,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_union_right _ (mem_neighbors.mpr (Classification.TwoDeepEdge.symmetry S.adjacent))
    · exact Finset.mem_union_left _ (mem_neighbors.mpr S.adjacent)
  have closed := closed_of_interior (D := M.diagram) T.full
  have inside : X ∪ Y ⊆ Q := by
    intro p hp
    rcases Finset.mem_union.mp hp with l | r
    · exact closed.neighbors _ dx p (mem_neighbors.mp l)
    · exact closed.neighbors _ dy p (mem_neighbors.mp r)
  have agree : (Q ∩ shellSites M.diagram.center) ∩ (X ∪ Y) = (X ∪ Y) \ deepSites M.diagram.center := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_,shell⟩,h⟩
      exact ⟨h,fun d => (Finset.mem_sdiff.mp d).2 shell⟩
    · rintro ⟨h,no⟩
      refine ⟨⟨inside h,?_⟩,h⟩
      by_contra notShell
      exact no (Finset.mem_sdiff.mpr ⟨T.full ▸ inside h,notShell⟩)
  have count := congrArg Finset.card agree
  rw [Finset.card_sdiff_of_subset deep, S.deep, Finset.card_pair S.xy] at count
  have le2 : 2 ≤ (X ∪ Y).card := by simpa [S.deep, Finset.card_pair S.xy] using Finset.card_le_card deep
  have split := Finset.card_inter_add_card_sdiff (Q ∩ shellSites M.diagram.center) (X ∪ Y)
  rw [←P.size_eq_shell_card, hk] at split
  have budget : X.card + Y.card + (shellTriangles M.diagram).card = 16 := H.degree_sum
  change ((Q ∩ shellSites M.diagram.center) \ (X ∪ Y)).card = _
  omega

structure Physical (S : Spine M.diagram (originalBlock M.root)) : Prop where
  edge : Pair M S.x S.y
  inactive : (inactiveShell S).card = (shellTriangles M.diagram).card
  inactive_faces : ∀ v ∈ inactiveShell S, ∀ f : M.diagram.Face, v ∈ f.val → f.val ⊆ originalBlock M.root →
    f ∈ shellTriangles M.diagram

include T in
theorem physical (hm : M.diagram.m = 30) (hb : M.diagram.B = 16) (hk : P.size = 12) : ∃ S, Physical M S := by
  obtain ⟨x,y,H⟩ := pair M P T hm hb hk
  obtain ⟨S⟩ := Classification.TwoFanAttachments.spine_of_edge M.diagram (originalBlock_subset M.root)
    (closed_of_interior T.full) H.allDeep H.adjacent
  have edge := census M P T hk S.xy S.deep S.adjacent
  exact ⟨S,edge,inactive_eq M P T S hk edge,fun _ hv _ hf sub => inactive_faces S T.full hv hf sub⟩

include T in
theorem rate_eq (hm : M.diagram.m = 30) (hb : M.diagram.B = 16) (hk : P.size = 12) :
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.pairRate M.diagram = DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.connectedRate (shellTriangles M.diagram).card := by
  obtain ⟨x,y,H⟩ := pair M P T hm hb hk
  have dx : x ∈ deepSites M.diagram.center := by rw [H.allDeep]; simp
  have dy : y ∈ deepSites M.diagram.center := by rw [H.allDeep]; simp
  exact ite_eq_left (show ∃ a ∈ deepSites M.diagram.center, ∃ b ∈ deepSites M.diagram.center,
    VoronoiAdjacent M.diagram.center a b from ⟨x,dx,y,dy,H.adjacent⟩)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore
end
