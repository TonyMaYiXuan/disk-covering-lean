module

public import DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10
public import DiskCovering.N28.Lower.B16.LowDegree.Marked11

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.PaidRings
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing Classification.AnnularReading

def paid (length : Nat) (r : Row) : Option (List Nat) := do
  let stem:=r.key/256
  if r.key%256≠110 ∨ stem/256^length≠ascii "ring:" then none else
    let w:=List.ofFn fun j : Fin length => stem/256^(length-1-j.val)%256-48
    if DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots w && r.charges.all (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w) then some w else none

def rows (k : Nat) : List (Σ keys : List Nat,Block keys) :=
  if k=9 then DiskCovering.N28.Lower.B16.LowDegree.Marked9.blocks else if k=10 then DiskCovering.N28.Lower.B16.LowDegree.Marked10.blocks else DiskCovering.N28.Lower.B16.LowDegree.Marked11.blocks

@[no_expose] def getBlock (k i : Nat) : Option (Σ keys : List Nat, Block keys) :=
  if k=9 then DiskCovering.N28.Lower.B16.LowDegree.Marked9.getBlock i else if k=10 then DiskCovering.N28.Lower.B16.LowDegree.Marked10.getBlock i else DiskCovering.N28.Lower.B16.LowDegree.Marked11.getBlock i

theorem getBlock_eq (k i : Nat) : getBlock k i = (rows k)[i]? := by
  unfold getBlock rows
  split
  · exact DiskCovering.N28.Lower.B16.LowDegree.Marked9.getBlock_eq i
  · split
    · exact DiskCovering.N28.Lower.B16.LowDegree.Marked10.getBlock_eq i
    · exact DiskCovering.N28.Lower.B16.LowDegree.Marked11.getBlock_eq i

def words (k : Nat) := (rows k).flatMap fun b => b.2.rows.filterMap (PaidRings.paid k)

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

/-- Each full-ring price charges only the original face at its
verified slot and the positive complementary 22-face patch. -/
theorem excludes {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev)
    (hk : 0<k ∧ k≤11) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    (hit : Classification.AnnularReading.word A S∈PaidRings.words k) : False := by
  obtain ⟨b,_,hw⟩ := List.mem_flatMap.mp hit
  obtain ⟨r,hr,good⟩ := List.mem_filterMap.mp hw
  let w := Classification.AnnularReading.word A S
  have fits : DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots w=true ∧ r.charges.all (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w)=true := by
    simp only [PaidRings.paid] at good
    split at good
    · cases good
    · split at good
      · next c =>
        have e := Option.some.inj good
        have valid := Bool.and_eq_true_iff.mp c
        change DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots (Classification.AnnularReading.word A S) = true ∧
          r.charges.all (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed (Classification.AnnularReading.word A S)) = true
        rw [←e]
        exact valid
      · cases good
  obtain ⟨O,H⟩ := Classification.AnnularReading.actual_faces A S h16 hk.1 Q ho
  obtain ⟨z,hz⟩ := DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.physical S O H h16 hk.2 ho hn hu hx hd fits.1
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.2.checked_rows r hr) z (fun q hq => hz q (List.all_eq_true.mp fits.2 q hq))

end
end DiskCovering.N28.Lower.B16.LowDegree.PaidRings
