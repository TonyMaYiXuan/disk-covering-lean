module

public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Support
public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Payment
meta import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Support
meta import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Payment

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Exterior
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularOrbit DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Energy.Area.Annulus
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- A non-saturated original block at sixteen owners would give one of the
699 nine-shell or 4555 ten-shell physical annuli checked by the source
single-leaf price inventory. No condition on the number of attachments
or on the location of the low-degree vertex is needed. -/
theorem original (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (hu : σ<upperRadius)
    (hs : (C.count,A.rim.size,DiskCovering.N28.Lower.Classification.SupportPrice.single A,DiskCovering.N28.Lower.Classification.SupportPrice.multiple A)∈DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)
    (missing : originalBlock A.root≠interiorSites d) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) : False := by
  have hc:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16] at hc
  have small := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨originalBlock_subset A.root,missing⟩)
  have sm : (originalBlock A.root).card≤11:=by omega
  have check : DiskCovering.N28.Lower.Classification.SupportPrice.originalRows.all (fun t=>decide (t.1=16→t.2.1=9 ∨ t.2.1=10 ∨ t.2.1=11))=true:=by native_decide
  let k:=A.rim.size
  have ks : k=9 ∨ k=10:=by
    have p:=(of_decide_eq_true (List.all_eq_true.mp check _ hs)) h16
    have r := A.root_off_rim
    change k < (originalBlock A.root).card at r
    change k=9 ∨ k=10 ∨ k=11 at p
    omega
  have pos : 0<k:=by omega
  let : NeZero k:=⟨Nat.ne_of_gt pos⟩
  choose width width_le step using at_site A hn h16
  let S:=DiskCovering.N28.Lower.Classification.AnnularOrbit.base A (k:=k) rfl
  let w:=List.ofFn (fun i=>width (S.map i))
  have len : w.length=k:=List.length_ofFn
  obtain ⟨O,left,right⟩:=DiskCovering.N28.Lower.Classification.AnnularReading.bounds_of_step A S width h16 pos step
  have atEnd (i : Fin w.length) : A.supportOwner (S.map (Fin.cast len i))=O.map (endpoint w i):=by
    apply C.owner_injective
    rw [A.supportOwner_eq]
    exact right (Fin.cast len i)
  have freq (a : Fin 16) : frequency w a=A.multiplicity (O.map a):=by
    let G:=(finCongr len).trans S.map
    rw [DiskCovering.N28.Lower.Classification.ActualCentral.Frame.multiplicity,DiskCovering.N28.Lower.Classification.ActualCentral.Frame.fiber,←card_comp G]
    unfold frequency
    apply congrArg Finset.card
    ext i
    simp [G,atEnd,O.map.injective.eq_iff]
  have si : singles w=DiskCovering.N28.Lower.Classification.SupportPrice.single A:=by simpa only [singles,DiskCovering.N28.Lower.Classification.SupportPrice.single,freq] using card_comp O.map (fun a=>A.multiplicity a=1)
  have mu : multiples w=DiskCovering.N28.Lower.Classification.SupportPrice.multiple A:=by simpa only [multiples,DiskCovering.N28.Lower.Classification.SupportPrice.multiple,freq] using card_comp O.map (fun a=>2≤A.multiplicity a)
  have eligible : supported w=true:=by
    apply decide_eq_true
    simpa only [len,si,mu,h16,k] using hs
  have digits (u : Nat) (h : u∈w) : u≤3:=by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact width_le _
  let start : Fin k:=⟨0,pos⟩
  let last : Fin k:=⟨k-1,by omega⟩
  have wrap : finRotate k last=start:=by
    apply Fin.ext;rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];simp [last,start,show k-1+1=k by omega]
  have endEq : A.supportOwner (S.edge last)=O.map (Fin.ofNat 16 w.sum):=by
    apply C.owner_injective
    rw [A.supportOwner_eq]
    have endpt:=right last
    change A.rim.support (S.edge last)=C.owner (O.map (Fin.ofNat 16 ((w.take (last.val+1)).sum))) at endpt
    rwa [show last.val+1=w.length by dsimp [last];omega,List.take_length] at endpt
  have startEq : DiskCovering.N28.Lower.Classification.AnnularReading.left A S start=O.map 0:=by simpa [start] using left start
  have cl : O.map (Fin.ofNat 16 w.sum)=O.map 0:=endEq.symm.trans
    (((DiskCovering.N28.Lower.Classification.AnnularReading.left_next A S last).symm.trans (congrArg (DiskCovering.N28.Lower.Classification.AnnularReading.left A S) wrap)).trans startEq)
  have mod : w.sum%16=0:=congrArg Fin.val (O.map.injective cl)
  have cap : w.sum≤3*k:=by
    rw [show w.sum = ∑ i : Fin k, width (S.map i) from List.sum_ofFn]
    calc
      _ ≤ ∑ _i : Fin k, (3 : Nat) := Finset.sum_le_sum fun i _ => width_le (S.map i)
      _ = 3*k := by simp [Finset.sum_const, Nat.mul_comm]
  have nz : w.sum≠0:=by
    intro zero
    have rep : w=List.replicate k 0:=List.eq_replicate_iff.mpr ⟨len,List.sum_eq_zero_iff_forall_eq_nat.mp zero⟩
    rw [rep] at eligible
    have h9 : supported (List.replicate 9 0)=false:=by native_decide
    have h10 : supported (List.replicate 10 0)=false:=by native_decide
    rcases ks with sz|sz <;> rw [sz] at eligible <;> contradiction
  have mass : w.sum=16:=by omega
  obtain ⟨m,turn,round,member⟩:=at_word ks w len mass digits eligible
  obtain ⟨T,eq⟩:=reindex_slots A width (k:=k) rfl m (by simpa only [len] using turn)
  let result:=List.ofFn (fun i=>width (T.map i))
  have len' : result.length=k:=List.length_ofFn
  change result=m.word w at eq
  rw [←eq] at round member
  obtain ⟨P,_,support⟩:=DiskCovering.N28.Lower.Classification.AnnularReading.bounds_of_step A T width h16 pos step
  let L : Layout A result:=
    { sixteen:=h16
      width:=by rw [len'];omega
      reverse:=m.flip
      outer:=P
      shell:=UnmarkedRing.Reading.castSource len' T
      support:=fun j=>by rw [cast_edge];exact support (Fin.cast len' j) }
  exact excludes ks len' round member L sm hn hu.le hz hd

end
end DiskCovering.N28.Lower.B16.LowDegree.Exterior
