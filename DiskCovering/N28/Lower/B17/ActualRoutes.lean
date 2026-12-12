module

public import DiskCovering.N28.Lower.B17.K9.Shell.DegreeGate
public import DiskCovering.N28.Lower.B17.K10.Shell.DegreeGate
public import DiskCovering.N28.Lower.B17.Port9.EarDomain
public import DiskCovering.N28.Lower.B17.K10.Ears
public import DiskCovering.N28.Lower.Classification.SingleEarReading

@[expose] public section

namespace DiskCovering.N28.Lower.B17.ActualRoutes
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral Classification.AnnularReading DiskCovering.N28.Lower.Energy.Area.BandWords
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- The 11 original interior sites either all belong to the root block, or
exactly one shell site lies outside the ten-site block. In the latter case
there are only two possible rim/deep counts. -/
theorem block_types (hb : C.count=17) :
    (originalBlock A.root=interiorSites d ∧
      ((A.rim.size=8 ∧ (deepSites d).card=3) ∨
       (A.rim.size=9 ∧ (deepSites d).card=2) ∨
       (A.rim.size=10 ∧ (deepSites d).card=1))) ∨
    (∃ p∈shellSites d,interiorSites d \ originalBlock A.root={p} ∧
      ((A.rim.size=8 ∧ (deepSites d).card=2) ∨
       (A.rim.size=9 ∧ (deepSites d).card=1))) := by
  let Q := originalBlock A.root
  have hi := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,hb] at hi
  have eleven : (interiorSites d).card=11 := by omega
  have inside : Q⊆interiorSites d := originalBlock_subset A.root
  have le := Finset.card_le_card inside
  have minQ := A.ten
  have lower := A.eight
  have upper := A.root_off_rim
  have D := B16.DeepCount.count_patch A
  change 10≤Q.card at minQ
  change A.rim.size<Q.card at upper
  change (deepSites d).card+A.rim.size=Q.card at D
  by_cases full : Q=interiorSites d
  · exact Or.inl ⟨full,by have h := congrArg Finset.card full; omega⟩
  · have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inside,full⟩)
    have one : (interiorSites d \ Q).card=1 := by rw [Finset.card_sdiff_of_subset inside]; omega
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have member : p∈interiorSites d \ Q := hp.symm ▸ Finset.mem_singleton_self p
    have pshell : p∈shellSites d := by
      by_contra no
      exact (Finset.mem_sdiff.mp member).2 (A.deep (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp member).1,no⟩))
    exact Or.inr ⟨p,pshell,hp,by omega⟩

/-- Three disjoint owner-face counts. The single-face case explicitly
retains its positively oriented skipped owner and true SOO advancing slot. -/
theorem owner_types (hb : C.count=17) (Q : originalBlock A.root=interiorSites d) :
    IsEmpty (OwnerFace d) ∨
    (∃ E : OwnerFace d, Fintype.card (OwnerFace d)=1 ∧ Nonempty (Classification.OuterEar.Reading A Q E)) ∨
    2≤Fintype.card (OwnerFace d) := by
  by_cases zero : Fintype.card (OwnerFace d)=0
  · exact Or.inl (Fintype.card_eq_zero_iff.mp zero)
  by_cases one : Fintype.card (OwnerFace d)=1
  · obtain ⟨E⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (OwnerFace d) by omega)
    exact Or.inr (Or.inl ⟨E,one,Classification.OuterEar.original_reading A (Or.inl hb) Q E one⟩)
  · exact Or.inr (Or.inr (by omega))

/-- A nine-shell physical remainder consists of a specified original word,
two deep vertices, the original deep stars' degree bounds and the matching
strict bound on their central patch. -/
theorem nine (hb : C.count=17) (hk : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (hp : PrivateWitnesses d σ) (span : ∀ i,A.advance i≤3) :
    (∃ (rev : Bool) (S : Reading 9 A.rim.size rev),appendDigits "" (word A S)∈K9.Shell.NineShell.Census.residual ∧
      (∀ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t → Port9.EarDomain.unpriced (appendDigits "" (word A S)) t=true) ∧
      ∀ z∈deepSites d,K9.Shell.NineShell.DegreeGate.rejected (appendDigits "" (word A S)) (neighbors d z).card=false) ∧
    (deepSites d).card=2 ∧
    (∀ z∈deepSites d,4≤(neighbors d z).card ∧ (neighbors d z).card≤9 ∧
      (DiskCovering.N28.Lower.B17.StarLoss.units (neighbors d z).card:ℝ)/10000*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A) ∧
    DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A < (201/100:ℝ)*upperRadius^2 := by
  have D := B16.DeepCount.count_patch A
  have hi := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,hb] at hi
  have cardQ := congrArg Finset.card Q
  obtain ⟨rev,S,hm,ports⟩ := Port9.EarDomain.physical A hb hk Q ho hn hu span
  refine ⟨⟨rev,S,hm,ports,?_⟩,by omega,?_,?_⟩
  · intro z hz
    exact K9.Shell.NineShell.DegreeGate.physical A S hb Q ho hn hu.le span hm hz
      (interior_degree_at_least_four A.diagram.normalized hp z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1))
      (DiskCovering.N28.Lower.B17.DeepDegree.nine A hb hk Q ho hn hu span hz)
  · intro z hz
    have lo := interior_degree_at_least_four A.diagram.normalized hp z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
    have hi := DiskCovering.N28.Lower.B17.DeepDegree.nine A hb hk Q ho hn hu span hz
    exact ⟨lo,hi,DiskCovering.N28.Lower.B17.StarLoss.patch A hb Q hn hz lo hi⟩
  · simpa [K9.Shell.NineShell.Census.cut] using K9.Shell.NineShell.Census.central_deficit A hb hk Q ho hn hu span

/-- The ten-shell input forces the actual original ears to avoid the 3,869
priced locations. It simultaneously forces two shell-only faces and the deep
vertex's degree range in that very patch. -/
theorem ten (hb : C.count=17) (hk : A.rim.size=10)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (hp : PrivateWitnesses d σ) (span : ∀ i,A.advance i≤3) :
    (∃ (rev : Bool) (S : Reading 10 A.rim.size rev),appendDigits "" (word A S)∈K10.Shell.TenShell.Census.residual ∧
      (∃ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t) ∧
      (∀ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t → Port10.EarDomain.unpriced (appendDigits "" (word A S)) t=true) ∧
      ∀ z∈deepSites d,K10.Shell.TenShell.DegreeGate.rejected (appendDigits "" (word A S)) (neighbors d z).card=false) ∧
    (∀ z∈deepSites d,4≤(neighbors d z).card ∧ (neighbors d z).card≤8 ∧
      (DiskCovering.N28.Lower.B17.StarLoss.units (neighbors d z).card:ℝ)/10000*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A) ∧
    2≤((Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)).filter (fun f => f.val⊆shellSites d)).card := by
  obtain ⟨Q,_⟩ | ⟨_,_,_,h⟩ := block_types A hb
  · obtain ⟨rev,S,hm,ear,ports⟩ := K10.TenEars.port A hb hk Q ho hn hu span
    refine ⟨⟨rev,S,hm,ear,ports,?_⟩,?_,
      DiskCovering.N28.Lower.B17.DeepDegree.two_shell_faces A hb hk Q ho hn hu span⟩
    · intro z hz
      exact K10.Shell.TenShell.DegreeGate.physical A S hb Q ho hn hu.le span hm hz
        (interior_degree_at_least_four A.diagram.normalized hp z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1))
        (DiskCovering.N28.Lower.B17.DeepDegree.ten A hb hk Q ho hn hu span hz)
    intro z hz
    have lo := interior_degree_at_least_four A.diagram.normalized hp z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
    have hi := DiskCovering.N28.Lower.B17.DeepDegree.ten A hb hk Q ho hn hu span hz
    exact ⟨lo,hi,DiskCovering.N28.Lower.B17.StarLoss.patch A hb Q hn hz lo (by omega)⟩
  · rcases h with h|h <;> omega

end
end DiskCovering.N28.Lower.B17.ActualRoutes
