module

public import DiskCovering.N28.Lower.Classification.OneDeepPatch
public import DiskCovering.N28.Lower.B17.Port10.EarDomain
meta import DiskCovering.N28.Lower.Classification.OneDeepPatch
meta import DiskCovering.N28.Lower.B17.Port10.EarDomain

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenEars
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.AnnularReading Classification.ActualCentral Classification.OneDeepPatch
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N28.Lower.Energy.Area.BandWords
open scoped Classical

private def consecutive (f : Tile 10) := decide (∃ t : Fin 10,∀ j : Fin 3,shell (t+Fin.ofNat 10 j.val)∈f)
private def earless : Space (Tile 10) (Tile 10) :=
  {space 10 with faces := (space 10).faces.filter (fun f => !consecutive f)}
private def shellFace (X : Finset (Tile 10)) := decide (∃ f∈X,Fin.last 10∉f)
private def test (X : Finset (Tile 10)) := earless.closed X && shellFace X

/-- No coface-complete ten-tile filling containing a shell-only triangle
can avoid every consecutive ear. The search follows an unsaturated edge. -/
private theorem empty : earless.search test 10 ∅=[] := by native_decide

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem existence (hb : C.count=17) (hk : A.rim.size=10) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) {rev : Bool} (S : Reading 10 A.rim.size rev) :
    ∃ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t := by
  have hi := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,hb] at hi
  have hc := B16.DeepCount.count_patch A
  rw [hk,Q] at hc
  have hz : A.root.val∈deepSites d := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have D : deepSites d={A.root.val} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hz,fun v hv =>
    Finset.card_le_one_iff.mp (by omega : (deepSites d).card≤1) hv hz⟩
  let T := chart S D
  have card : T.patch.card=10 := by
    have c := T.count
    have hq := congrArg Finset.card Q
    omega
  have R := represents S D hk hu hn
  by_contra! none
  have absent {f : Tile 10} (hf : f∈T.patch) : consecutive f=false := by
    cases h : consecutive f with
    | false => rfl
    | true =>
      obtain ⟨t,covers⟩ := of_decide_eq_true h
      have hp : T.push f∈faceSets d (originalBlock A.root) := (Finset.mem_filter.mp hf).2
      exact False.elim (none t ⟨⟨T.push f,(Finset.mem_filter.mp hp).1⟩,fun j =>
        Finset.mem_map.mpr ⟨_,covers j,onShell S D _⟩⟩)
  have R' : earless.Represents T.patch :=
    ⟨fun t ht => List.mem_filter.mpr ⟨R.listed t ht,by simp only [absent ht,Bool.not_false]⟩,
      R.allowed,R.limit,R.exact_count⟩
  have sf := DiskCovering.N28.Lower.B17.DeepDegree.two_shell_faces A hb hk Q ho hn hu span
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0<((Geometry.CentralPatch.CentralPatchBoundary.faces d
    (originalBlock A.root)).filter (fun f => f.val⊆shellSites d)).card)
  obtain ⟨inside,on⟩ := Finset.mem_filter.mp hf
  have fm : f.val∈faceSets d (originalBlock A.root) :=
    Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp inside).2⟩
  rw [←T.push_patch] at fm
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp fm
  have pure : Fin.last 10∉t := by
    intro hm
    have mem : T.node (Fin.last 10)∈T.push t := Finset.mem_map.mpr ⟨_,hm,rfl⟩
    rw [he,show T.node (Fin.last 10)=A.root.val by simp [T,chart]] at mem
    exact A.rootDeep (on mem)
  have complete := earless.complete R' test (Bool.and_eq_true_iff.mpr
    ⟨earless.closed_of_represents R',decide_eq_true ⟨t,ht,pure⟩⟩)
  rw [card,empty] at complete
  exact List.not_mem_nil complete

/-- A residual word has an actual ear at one of its surviving paid-port
complements. In particular every word priced at all ten locations is gone. -/
theorem port (hb : C.count=17) (hk : A.rim.size=10) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) :
    ∃ (rev : Bool) (S : Reading 10 A.rim.size rev),appendDigits "" (word A S)∈Shell.TenShell.Census.residual ∧
      (∃ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t) ∧
      ∀ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t → Port10.EarDomain.unpriced (appendDigits "" (word A S)) t=true := by
  obtain ⟨rev,S,hm,hr⟩ := Port10.EarDomain.physical A hb hk Q ho hn hu span
  exact ⟨rev,S,hm,existence A hb hk Q ho hn hu span S,hr⟩

end
end DiskCovering.N28.Lower.B17.K10.TenEars
