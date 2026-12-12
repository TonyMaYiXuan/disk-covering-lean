module

public import DiskCovering.N28.Lower.B15.LeafDomain
meta import DiskCovering.N28.Lower.B15.LeafDomain

@[expose] public section

namespace DiskCovering.N28.Lower.B15.SingleLeaf
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Classification.AnnularReading Classification.AnnularOrbit Classification.AnnularCensus
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B15.LeafWord DiskCovering.N28.Lower.B15.LeafRingGeometry
open scoped Classical BigOperators
noncomputable section

private theorem lower : ∀ r∈Classification.SupportPrice.originalRows,r.1=15 → 9≤r.2.1 := by native_decide

private theorem zero_table : ∀ t ∈ Classification.SupportPrice.originalRows, t.1=15 →
    (t.2.1=9 → 9≤t.2.2.1+t.2.2.2) ∧
    (t.2.1=10 → 8≤t.2.2.1+t.2.2.2) ∧ (t.2.1=11 → 6≤t.2.2.1+t.2.2.2) := by native_decide

/-- An arbitrary private original fifteen-owner cover has a saturated central
block. A putative exterior site supplies the physical leaf loss, the ordered
shell supports and the common Voronoi witnesses used by the original rows. -/
theorem saturated {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    (h15 : C.count=15) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    originalBlock A.root=interiorSites d := by
  obtain sat|⟨one,size⟩ := DiskCovering.N28.Lower.B15.LeafCount.counts A h15 hn hp free
  · exact sat
  exfalso
  obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<(interiorSites d \ originalBlock A.root).card by omega)
  obtain ⟨pi,po⟩ := Finset.mem_sdiff.mp pm
  obtain ⟨v,vQ,vp,_⟩ := DiskCovering.N28.Lower.B15.ExteriorLeaves.original A h15 hn free p pi po
  obtain ⟨L⟩ := DiskCovering.N28.Lower.B15.CapSeparation.attached_patch A h15 hn vQ po (mem_interiorSites.mp pi) vp
  have bound := DiskCovering.N28.Lower.B15.LeafCount.owner_area L hn A.diagram.normalized hp (mem_interiorSites.mp (originalBlock_subset A.root vQ))
  obtain ⟨W⟩ := exists_word A h15 free hn
  have shape := Classification.SupportPrice.survivors A (by decide) (by omega) hu hn
  have lb := lower _ shape h15
  have upper := A.root_off_rim
  have zeros := zero_budget A W hu hn
  have ts := LeafWord.Word.triplets A W free hn
  obtain ⟨z9,z10,z11⟩ := zero_table _ shape h15
  dsimp only at lb z9 z10 z11
  have digs {k rev} (S : Reading k A.rim.size rev) (q : Nat) (hq : q∈entries A W S) : q∈Classification.AnnularCensus.digits := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    have := W.upper (S.map i)
    simp only [Classification.AnnularCensus.digits,List.mem_cons,List.not_mem_nil,or_false]
    omega
  rcases (show A.rim.size=9 ∨ A.rim.size=10 ∨ A.rim.size=11 by omega) with k|k|k
  · let S := base A k
    let w := entries A W S
    have len : w.length=9 := List.length_ofFn
    have n0 : (Finset.univ.filter (fun i => W.width i=0)).card=0 := by have := z9 k; omega
    have zero : w.count 0≤0 := by simp only [w, DiskCovering.N28.Lower.B15.LeafWord.count]; omega
    obtain ⟨ot,price⟩ := DiskCovering.N28.Lower.B15.LeafDomain.route9 w len
      (DiskCovering.N28.Lower.B15.LeafWord.sum A W S (by decide) (by decide) free hu hn) (digs S) zero (by simpa only [w, DiskCovering.N28.Lower.B15.LeafWord.count] using ts)
    obtain ⟨T,read⟩ := reindex_slots A W.width k (selectMove w) ot
    let E := from_original W T (w:=entries A W T) rfl (by decide) (by decide)
    have moved : (List.ofFn (fun j => W.width (T.map j))) = (selectMove w).word w := read
    have accepted : appendDigits "nine_leaf_" (List.ofFn (fun j => W.width (T.map j))) ∈
        DiskCovering.N28.Lower.B15.AnnularFans.keyGroups.flatten := by rw [moved]; exact price
    exact DiskCovering.N28.Lower.B15.LeafNine.excluded E hn hu.le bound size (fun j => W.upper (T.map j)) accepted
  · let S := base A k
    let w := entries A W S
    have len : w.length=10 := List.length_ofFn
    have zero : w.count 0≤2 := by simp only [w, DiskCovering.N28.Lower.B15.LeafWord.count]; have := z10 k; omega
    obtain ⟨ot,key⟩ := DiskCovering.N28.Lower.B15.LeafDomain.route10 w len
      (DiskCovering.N28.Lower.B15.LeafWord.sum A W S (by decide) (by decide) free hu hn) (digs S) zero (by simpa only [w, DiskCovering.N28.Lower.B15.LeafWord.count] using ts)
    obtain ⟨_,_,r,_,eq,valid⟩ := DiskCovering.N28.Lower.B15.LeafRings.at_key _ key
    obtain ⟨T,read⟩ := reindex_slots A W.width k (selectMove w) ot
    let E := from_original W T (w:=r.source.word) (eq.trans read.symm) (by decide) (by decide)
    exact DiskCovering.N28.Lower.B15.LeafRingGeometry.excludes valid E hn hu.le bound size
  · let S := base A k
    let w := entries A W S
    have len : w.length=11 := List.length_ofFn
    have zero : w.count 0≤5 := by simp only [w, DiskCovering.N28.Lower.B15.LeafWord.count]; have := z11 k; omega
    obtain ⟨ot,key⟩ := DiskCovering.N28.Lower.B15.LeafDomain.route11 w len
      (DiskCovering.N28.Lower.B15.LeafWord.sum A W S (by decide) (by decide) free hu hn) (digs S) zero (by simpa only [w, DiskCovering.N28.Lower.B15.LeafWord.count] using ts)
    obtain ⟨_,_,r,_,eq,valid⟩ := DiskCovering.N28.Lower.B15.LeafRings.at_key _ key
    obtain ⟨T,read⟩ := reindex_slots A W.width k (selectMove w) ot
    let E := from_original W T (w:=r.source.word) (eq.trans read.symm) (by decide) (by decide)
    exact DiskCovering.N28.Lower.B15.LeafRingGeometry.excludes valid E hn hu.le bound size

end
end DiskCovering.N28.Lower.B15.SingleLeaf
