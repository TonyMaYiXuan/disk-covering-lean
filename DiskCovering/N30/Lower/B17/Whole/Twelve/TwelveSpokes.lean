module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLocalLink
public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger
public import DiskCovering.N30.Lower.B18.K10.Cuts
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N30.Lower.B18.K10.Cuts
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLocalLink
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSpokes
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N30.Lower.B17.OneDeep B18.Planar.B18Actual

abbrev I := Fin 12

def possible (A : Finset I) (i j : I) : Prop :=
  let k:=j-i
  k=1 ∨ k= -1 ∨
    ((k=2 ∨ k=3) ∧ ∀ u∈B18.K10.B18Actual.TenCuts.middle k, i+u∉A) ∨
    ((k= -2 ∨ k= -3) ∧ ∀ u∈B18.K10.B18Actual.TenCuts.after k, i+u∉A)
instance (A : Finset I) (i j : I) : Decidable (possible A i j) := by unfold possible;infer_instance

def chain (A : Finset I) : Prop :=
  ∀ i∈A, 2≤(A.filter fun j=>possible A i j).card
instance (A : Finset I) : Decidable (chain A) := by unfold chain;infer_instance

def ee (A : Finset I) := (Finset.univ : Finset I).filter fun i=>i∉A ∧ i+1∉A
def shortRuns (A : Finset I) : Prop := ∀ i : I, i∈A ∨ i+1∈A ∨ i+2∈A
instance (A : Finset I) : Decidable (shortRuns A) := by unfold shortRuns;infer_instance

/-- Each of the actual deep spokes has two distinct actual link neighbors. After the
short-side cut, these neighbors can only be its first surviving neighbors on either side. -/
private theorem checks : (Finset.univ : Finset I).powerset.checkAll
    (fun A=>decide (5≤A.card → chain A → shortRuns A ∧ A.card+2*(ee A).card≤12))=true := by
  native_decide

theorem short_of_chain (A : Finset I) (large : 5≤A.card) (h : chain A) :
    shortRuns A ∧ A.card+2*(ee A).card≤12 :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp checks A (Finset.mem_powerset.mpr (Finset.subset_univ _))) large h

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=12)
local notation "D" => M.diagram

def labels (z : Fin M.diagram.m) := Finset.univ.filter fun j : I=> B18.K10.B18Actual.TenCuts.site M P hk j∈neighbors M.diagram.center z

theorem labels_image {z : Fin M.diagram.m} (whole : originalBlock M.root=Q D) (single : deepSites M.diagram.center={z}) :
    (labels M P hk z).image (B18.K10.B18Actual.TenCuts.site M P hk)=neighbors M.diagram.center z := by
  ext r
  constructor
  · intro hit
    obtain ⟨j,present,rfl⟩:=Finset.mem_image.mp hit
    exact (Finset.mem_filter.mp present).2
  · intro hit
    obtain ⟨j,eq⟩:=OneDeep.EdgeGroups.on_rim M P whole single hit
    have same : B18.K10.B18Actual.TenCuts.site M P hk (j.cast hk)=r := by simpa [B18.K10.B18Actual.TenCuts.site] using eq
    exact Finset.mem_image.mpr ⟨j.cast hk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm ▸ hit⟩,same⟩

theorem labels_card {z : Fin M.diagram.m} (whole : originalBlock M.root=Q D) (single : deepSites M.diagram.center={z}) :
    (labels M P hk z).card=(neighbors M.diagram.center z).card := by
  have inj : Function.Injective (B18.K10.B18Actual.TenCuts.site M P hk) :=
    fun _ _ h=>Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective h))
  rw [←labels_image M P hk whole single,Finset.card_image_of_injective _ inj]

theorem original_bond {z : Fin M.diagram.m} (deep : z∈deepSites M.diagram.center) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q D) (i j : I)
    (bond : VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.site M P hk i) (B18.K10.B18Actual.TenCuts.site M P hk j)) :
    possible (labels M P hk z) i j := by
  let k:=j-i
  by_cases one : k=1
  · exact Or.inl one
  by_cases rev : k= -1
  · exact Or.inr (Or.inl rev)
  have ne : i≠j := fun e=>bond.1 (congrArg (B18.K10.B18Actual.TenCuts.site M P hk) e)
  have prop : B18.K10.B18Actual.TenCuts.ProperChord k:=⟨fun e=>ne (sub_eq_zero.mp e).symm,one,rev⟩
  have recover (v : I) : B18.K10.B18Actual.TenCuts.vertex M P hk i (v-i)=B18.K10.B18Actual.TenCuts.site M P hk v :=
    congrArg (B18.K10.B18Actual.TenCuts.site M P hk) (by abel)
  have edge : VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.vertex M P hk i 0) (B18.K10.B18Actual.TenCuts.vertex M P hk i k) := by
    change VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.site M P hk (i+0)) (B18.K10.B18Actual.TenCuts.vertex M P hk i (j-i))
    rw [add_zero,recover j]
    exact bond
  have sp:=Classification.ShortCaps.mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨W,_,row,inactive⟩:=B18.K10.B18Actual.TenCuts.actual_chord_all M P hk i (Or.inr (Or.inr rfl))
    hm (Or.inl hb) sp whole k prop edge
  let U:=Finset.univ.filter (fun u : I=>B18.K10.B18Actual.TenCuts.vertex M P hk i u∈Classification.ThreeEdge.insideSites D W.C)
  have off (u : I) (mem : u∈U) : i+u∉labels M P hk z := by
    intro hit
    exact inactive u (Finset.mem_filter.mp mem).2 z deep (mem_neighbors.mp (Finset.mem_filter.mp hit).2).symm
  rcases row with ⟨size,forward⟩ | ⟨size,back⟩
  · exact Or.inr (Or.inr (Or.inl ⟨size,fun u h=>by dsimp only [k] at forward; rw [← forward] at h; exact off u (by simpa [U] using h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨size,fun u h=>by dsimp only [k] at back; rw [← back] at h; exact off u (by simpa [U] using h)⟩))

theorem fromModel {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q D) : chain (labels M P hk z) := by
  have deep : z∈deepSites M.diagram.center := by rw [single];simp
  let G:=activeLink M.diagram.center z
  let A:=labels M P hk z
  intro i active
  let u : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor M.diagram.center z:=⟨B18.K10.B18Actual.TenCuts.site M P hk i,mem_neighbors.mp (Finset.mem_filter.mp active).2⟩
  have two : (G.neighborFinset u).card=2 := by
    rw [G.card_neighborFinset_eq_degree]
    exact activeLink_degree_two M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1) u
  obtain ⟨x,y,distinct,both⟩:=Finset.card_eq_two.mp two
  have choose (x : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor M.diagram.center z) (h : x∈G.neighborFinset u) :
      ∃ j∈A.filter (fun j=>possible A i j), B18.K10.B18Actual.TenCuts.site M P hk j=x.val := by
    have orig : x.val∈A.image (B18.K10.B18Actual.TenCuts.site M P hk) := by
      rw [show A.image (B18.K10.B18Actual.TenCuts.site M P hk)=_ from labels_image M P hk whole single]
      exact mem_neighbors.mpr x.property
    obtain ⟨j,ja,same⟩:=Finset.mem_image.mp orig
    have adj := (activeLink_edge_sites M.diagram.normalizedCover ((G.mem_neighborFinset u x).mp h)).2.2
    have ed : VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.site M P hk i) (B18.K10.B18Actual.TenCuts.site M P hk j) := same.symm ▸ adj
    exact ⟨j,Finset.mem_filter.mpr ⟨ja,original_bond M P hk deep hm hb whole i j ed⟩,same⟩
  obtain ⟨j,ja,xj⟩:=choose x (both.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨k,ka,yk⟩:=choose y (both.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ne : j≠k := fun e=>distinct (Subtype.ext (xj.symm.trans ((congrArg (B18.K10.B18Actual.TenCuts.site M P hk) e).trans yk)))
  have sub : ({j,k}:Finset I)⊆A.filter (fun u=>possible A i u) := Finset.insert_subset_iff.mpr ⟨ja,Finset.singleton_subset_iff.mpr ka⟩
  have count:=Finset.card_le_card sub
  simpa only [Finset.card_pair ne] using count

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSpokes
