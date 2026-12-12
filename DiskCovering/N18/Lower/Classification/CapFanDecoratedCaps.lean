module

public import DiskCovering.N18.Lower.Classification.CapFanRootProduction
public import DiskCovering.N18.Lower.Classification.KernelPhysicalLabeling

@[expose] public section

/-! The rooted-cap producer retains the full literal cap table and every
original owner position, so it can be attached directly to an actual BBI
fan.  Empty caps are included at genuine original boundary edges. -/

namespace DiskCovering.N18.Lower.Classification.Census

theorem list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs : List α) : (xs.map f).toFinset = xs.toFinset.image f := by
  ext x
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]

theorem tableSets_finFaceTable {n : Nat} (fs : Finset (Finset (Fin n))) :
    tableSets (finFaceTable fs)=fs.image (fun f => f.image Fin.val) := by
  exact tableSets_finiteFaceTable _

end DiskCovering.N18.Lower.Classification.Census

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (arcCapA fourRodCap)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

def capActualFaces (z : ℤ) (c : DiskCovering.N18.Lower.Classification.Census.Cap) : Finset (Finset (Vertex P)) :=
  (DiskCovering.N18.Lower.Classification.Census.tableSets c.faces).image (fun f =>
    f.image (fun j : Nat => P.boundary.owner (P.ownerIndex (z+(j : ℤ)))))

theorem OwnerChordCap.literal_faces {z : ℤ} {d : Nat} {hd hspan hchord}
    (C : OwnerChordCap P z d hd hspan hchord) :
    (Finset.univ.filter (fun f : Face P => C.coeff f≠0)).image (fun f => f.val)=
      capActualFaces P z (C.cap P) := by
  let ring := ownerRing P z d hd hspan hchord
  have hvertices := ring.BBB_filling_supported_vertices P C.coeff C.fill C.onlyBBB
  change _=(DiskCovering.N18.Lower.Classification.Census.tableSets (DiskCovering.N18.Lower.Classification.Census.finFaceTable (ring.codedFaces P C.coeff))).image _
  rw [DiskCovering.N18.Lower.Classification.Census.tableSets_finFaceTable,Finset.image_image]
  change (Finset.univ.filter (fun f : Face P => C.coeff f≠0)).image (fun f => f.val) =
    (ring.codedFaces P C.coeff).image (fun s =>
      (s.image Fin.val).image (fun j : Nat => P.boundary.owner (P.ownerIndex (z+(j : ℤ)))))
  have hcombine (s : Finset (Fin (d+1))) :
      (s.image Fin.val).image (fun j : Nat => P.boundary.owner (P.ownerIndex (z+(j : ℤ))))=
        s.image ring.vertex := by
    rw [Finset.image_image]
    rfl
  have heq : (ring.codedFaces P C.coeff).image (fun s =>
      (s.image Fin.val).image (fun j : Nat => P.boundary.owner (P.ownerIndex (z+(j : ℤ))))) =
      (ring.codedFaces P C.coeff).image (fun s => s.image ring.vertex) := by
    apply Finset.image_congr
    intro s _
    exact hcombine s
  rw [heq]
  rw [ActualRing.codedFaces,Finset.image_image]
  apply Finset.image_congr
  intro f hf
  symm
  exact ring.codeFace_image P f (hvertices f (Finset.mem_filter.mp hf).2)

/-- The complete output attached to a BBI face, before choosing the final
outer rotation/direction. The first position is in the original owner ring.
-/
structure DecoratedRootCap (f : BBIFace P) extends RootFilling P f where
  first : Fin P.boundary.count
  cap : DiskCovering.N18.Lower.Classification.Census.Cap
  admissible : DiskCovering.N18.Lower.Classification.Census.CapDissection (P.boundary.count-11) cap
  root_eq : f.root P=s(P.boundary.owner (P.ownerIndex (first.val : ℤ)),
    P.boundary.owner (P.ownerIndex ((first.val : ℤ)+(DiskCovering.N18.Lower.Classification.Census.capWeight cap : ℤ))))
  literal_faces :
    (Finset.univ.filter (fun g : Face P => coeff g≠0)).image (fun g => g.val)=
      capActualFaces P (first.val : ℤ) cap
  responsibility_span :
    P.ownerTurn ((first.val : ℤ)+((DiskCovering.N18.Lower.Classification.Census.capWeight cap+1 : Nat) : ℤ))-
      P.ownerTurn (first.val : ℤ)<(fourRodCap : ℝ)

theorem decoratedRootCap_exists (L : RawInnerLabeling P) (f : BBIFace P) :
    Nonempty (DecoratedRootCap P f) := by
  have hB : P.boundary.count≤13 := by
    have h := L.boundary_branches P
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  by_cases hboundary : boundaryEdge P (f.root P)
  · obtain ⟨first,_,hfirst⟩ := Finset.mem_image.mp hboundary
    let coeff : Face P → ZMod 2 := 0
    have hroot : f.root P=s(P.boundary.owner (P.ownerIndex (first.val : ℤ)),
        P.boundary.owner (P.ownerIndex ((first.val : ℤ)+1))) := by
      rw [P.ownerIndex_succ,ownerIndex_nat_first P]
      exact hfirst.symm
    have hspan : P.ownerTurn ((first.val : ℤ)+2)-P.ownerTurn (first.val : ℤ)<
        (fourRodCap : ℝ) := by
      have h := (P.ownerTurn_span_bounds (first.val : ℤ) 2).2
      have hconstant : 2*(arcCapA : ℝ)<(fourRodCap : ℝ) := by norm_num [arcCapA,fourRodCap]
      norm_num only [Nat.cast_ofNat] at h
      exact h.trans_lt hconstant
    refine ⟨{
      coeff := coeff
      onlyBBB := ?_
      boundary_isolation := ?_
      root_nonzero := ?_
      first := first
      cap := ⟨0,[]⟩
      admissible := ?_
      root_eq := ?_
      literal_faces := ?_
      responsibility_span := ?_ }⟩
    · intro g hg
      exact False.elim (hg rfl)
    · intro e he
      exact False.elim (he (by simp [coeff,rawBoundary,DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary]))
    · intro hn
      exact False.elim (hn hboundary)
    · refine ⟨Nat.zero_le _,?_⟩
      exact DiskCovering.N18.Lower.Classification.Census.PolygonDissection.degenerate (by norm_num)
    · simpa only [DiskCovering.N18.Lower.Classification.Census.capWeight,Nat.zero_add,Nat.cast_one] using hroot
    · simp [coeff,capActualFaces,DiskCovering.N18.Lower.Classification.Census.tableSets]
    · simpa only [DiskCovering.N18.Lower.Classification.Census.capWeight,Nat.zero_add,show (1+1 : Nat)=2 by omega,
        Nat.cast_ofNat] using hspan
  · obtain ⟨first,d,hd,hshort,hroot⟩ := BBI_short_root_path P L f
    have hd2 : 2≤d := by
      by_contra hn
      have hd1 : d=1 := by omega
      apply hboundary
      rw [hroot,hd1,Nat.cast_one,P.ownerIndex_succ]
      exact Finset.mem_image.mpr ⟨P.ownerIndex (first.val : ℤ),Finset.mem_univ _,rfl⟩
    have hadj : (graph P).Adj (P.boundary.owner (P.ownerIndex (first.val : ℤ)))
        (P.boundary.owner (P.ownerIndex ((first.val : ℤ)+(d : ℤ)))) := by
      have he := incident_edge P f.val.val _ (f.root_incident P)
      rw [hroot] at he
      simpa only [SimpleGraph.mem_edgeSet] using he
    obtain ⟨C⟩ := actual_owner_chord_cap P L (first.val : ℤ) d hd2 hshort hadj
    have hw : DiskCovering.N18.Lower.Classification.Census.capWeight (C.cap P)=d := by
      change d-1+1=d
      omega
    have hspan := (actual_BB_short_chord_bound P (first.val : ℤ) d hd2 hB hshort hadj).1
    refine ⟨{
      toRootFilling := C.toRootFilling P f hroot
      first := first
      cap := C.cap P
      admissible := C.admissible P
      root_eq := ?_
      literal_faces := C.literal_faces P
      responsibility_span := ?_ }⟩
    · simpa only [hw] using hroot
    · simpa only [hw] using hspan

def actualDecoratedRootCap (L : RawInnerLabeling P) (f : BBIFace P) : DecoratedRootCap P f :=
  Classical.choice (decoratedRootCap_exists P L f)

def DecoratedRootCap.positioned {f : BBIFace P} (C : DecoratedRootCap P f) :
    DiskCovering.N18.Lower.Classification.Census.PositionedCap := ⟨C.first.val,C.cap⟩

theorem DecoratedRootCap.positioned_mem {f : BBIFace P} (C : DecoratedRootCap P f) :
    C.positioned P∈DiskCovering.N18.Lower.Classification.Census.positionedCaps P.boundary.count :=
  DiskCovering.N18.Lower.Classification.Census.positioned_cap_mem C.first.isLt C.admissible

theorem DecoratedRootCap.weight_pos {f : BBIFace P} (C : DecoratedRootCap P f) :
    0<DiskCovering.N18.Lower.Classification.Census.capWeight C.cap := by unfold DiskCovering.N18.Lower.Classification.Census.capWeight; omega

theorem DecoratedRootCap.weight_le_three {f : BBIFace P} (L : RawInnerLabeling P)
    (C : DecoratedRootCap P f) : DiskCovering.N18.Lower.Classification.Census.capWeight C.cap≤3 := by
  have hb := L.boundary_branches P
  have he := C.admissible.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  unfold DiskCovering.N18.Lower.Classification.Census.capWeight
  omega

theorem decorated_caps_cover_BBB (L : RawInnerLabeling P) :
    ∀ g : Face P, BBB P g →
      ∃ f : BBIFace P, (actualDecoratedRootCap P L f).coeff g≠0 := by
  obtain ⟨D⟩ := originFace_exists P
  exact root_caps_cover_all_BBB P
    (fun f => (actualDecoratedRootCap P L f).toRootFilling) D

end
end DiskCovering.N18.Lower.Classification.ActualDisk
