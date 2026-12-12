module

public import DiskCovering.N18.Lower.Classification.CapFanRootCaps
meta import DiskCovering.N18.Lower.Classification.CapFanRootCaps

@[expose] public section

/-! Every original BBI face supplies its own actual rooted BBB cap. -/

namespace DiskCovering.N18.Lower.Classification.Census

def ShortIndexPath (B : Nat) (i j : Fin B) : Prop :=
  ∃ first : Fin B, ∃ d : Fin 8, 1≤d.val ∧ 2*d.val≤B ∧
    s(i,j)=s(first,(finRotate B)^[d.val] first)

instance (B : Nat) (i j : Fin B) : Decidable (ShortIndexPath B i j) := by
  unfold ShortIndexPath
  infer_instance

theorem shortIndexPath_11 : ∀ i j : Fin 11, i≠j → ShortIndexPath 11 i j := by native_decide
theorem shortIndexPath_12 : ∀ i j : Fin 12, i≠j → ShortIndexPath 12 i j := by native_decide
theorem shortIndexPath_13 : ∀ i j : Fin 13, i≠j → ShortIndexPath 13 i j := by native_decide

theorem shortIndexPath {B : Nat} (hB : B∈([11,12,13] : List Nat))
    (i j : Fin B) (hij : i≠j) : ShortIndexPath B i j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact shortIndexPath_11 i j hij
  · exact shortIndexPath_12 i j hij
  · exact shortIndexPath_13 i j hij

end DiskCovering.N18.Lower.Classification.Census

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

theorem ownerIndex_nat_first (i : Fin P.boundary.count) : P.ownerIndex (i.val : ℤ)=i := by
  exact Census.PhysicalAngleBase.cyclicIndex_nat P.boundary.count_pos i

theorem ownerIndex_add_nat (z : ℤ) (d : Nat) :
    P.ownerIndex (z+(d : ℤ))=(finRotate P.boundary.count)^[d] (P.ownerIndex z) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have heq : z+((d+1 : Nat) : ℤ)=(z+(d : ℤ))+1 := by push_cast; ring
      rw [heq,P.ownerIndex_succ,ih,Function.iterate_succ_apply']

theorem RawInnerLabeling.boundary_branches (L : RawInnerLabeling P) :
    P.boundary.count∈([11,12,13] : List Nat) := by
  have hb := L.branch_mem
  have hbc := L.boundary_count
  simp only [DiskCovering.N18.Lower.Classification.Census.branches,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with hb | hb | hb | hb | hb <;> rw [hb] at hbc <;>
    simp only at hbc <;> simp [hbc]

theorem BBI_short_root_path (L : RawInnerLabeling P) (f : BBIFace P) :
    ∃ first : Fin P.boundary.count, ∃ d : Nat,
      1≤d ∧ 2*d≤P.boundary.count ∧
      f.root P=s(P.boundary.owner (P.ownerIndex (first.val : ℤ)),
        P.boundary.owner (P.ownerIndex ((first.val : ℤ)+(d : ℤ)))) := by
  obtain ⟨first,d,hd,hshort,hpair⟩ := DiskCovering.N18.Lower.Classification.Census.shortIndexPath (L.boundary_branches P)
    (f.owner0 P) (f.owner1 P) (f.owner_pair P).1
  refine ⟨first,d.val,hd,hshort,?_⟩
  rw [ownerIndex_add_nat P,ownerIndex_nat_first P]
  change s(P.boundary.owner (f.owner0 P),P.boundary.owner (f.owner1 P))=_
  rcases Sym2.eq_iff.mp hpair with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · rw [h0,h1]
  · rw [h0,h1]
    exact Sym2.eq_swap

theorem ownerRing_edge_boundary_or_root (z : ℤ) (d : Nat) (hd : 2≤d)
    (hspan : d+1≤P.boundary.count) (hchord) (i : Fin (d+1)) :
    boundaryEdge P ((ownerRing P z d hd hspan hchord).edge P i).val ∨
      ((ownerRing P z d hd hspan hchord).edge P i).val=
        s(P.boundary.owner (P.ownerIndex z),
          P.boundary.owner (P.ownerIndex (z+(d : ℤ)))) := by
  by_cases hi : i.val<d
  · left
    have hn : (finRotate (d+1) i).val=i.val+1 := by
      rw [finRotate_val,Nat.mod_eq_of_lt (by omega)]
    have hindex : z+((i.val+1 : Nat) : ℤ)=(z+(i.val : ℤ))+1 := by push_cast; ring
    change s(P.boundary.owner (P.ownerIndex (z+(i.val : ℤ))),
      P.boundary.owner (P.ownerIndex (z+((finRotate (d+1) i).val : ℤ))))∈boundaryEdges P
    rw [hn,hindex,P.ownerIndex_succ]
    exact Finset.mem_image.mpr ⟨P.ownerIndex (z+(i.val : ℤ)),Finset.mem_univ _,rfl⟩
  · right
    have hilast : i.val=d := by have := i.isLt; omega
    have hn : (finRotate (d+1) i).val=0 := by rw [finRotate_val,hilast,Nat.mod_self]
    change s(P.boundary.owner (P.ownerIndex (z+(i.val : ℤ))),
      P.boundary.owner (P.ownerIndex (z+((finRotate (d+1) i).val : ℤ))))=_
    rw [hilast,hn,Nat.cast_zero,add_zero]
    exact Sym2.eq_swap

theorem ownerRing_last_edge (z : ℤ) (d : Nat) (hd : 2≤d)
    (hspan : d+1≤P.boundary.count) (hchord) :
    ((ownerRing P z d hd hspan hchord).edge P (Fin.last d)).val=
      s(P.boundary.owner (P.ownerIndex z),
        P.boundary.owner (P.ownerIndex (z+(d : ℤ)))) := by
  have hn : (finRotate (d+1) (Fin.last d)).val=0 := by rw [finRotate_val]; simp
  change s(P.boundary.owner (P.ownerIndex (z+(d : ℤ))),
    P.boundary.owner (P.ownerIndex (z+((finRotate (d+1) (Fin.last d)).val : ℤ))))=_
  rw [hn,Nat.cast_zero,add_zero]
  exact Sym2.eq_swap

def OwnerChordCap.toRootFilling {z : ℤ} {d : Nat} {hd hspan hchord}
    (C : OwnerChordCap P z d hd hspan hchord) (f : BBIFace P)
    (hroot : f.root P=s(P.boundary.owner (P.ownerIndex z),
      P.boundary.owner (P.ownerIndex (z+(d : ℤ))))) : RootFilling P f where
  coeff := C.coeff
  onlyBBB := C.onlyBBB
  boundary_isolation := by
    intro e he
    have hvalue := congrFun (rawBoundary_eq_lift P C.coeff
      ((ownerRing P z d hd hspan hchord).chain P) C.fill) e
    rw [hvalue] at he
    by_cases hedge : e∈(graph P).edgeSet
    · rw [liftChain,dite_eq_left hedge] at he
      obtain ⟨i,hi⟩ := (ownerRing P z d hd hspan hchord).chain_support P ⟨e,hedge⟩ he
      have heq := congrArg Subtype.val hi
      change e = ((ownerRing P z d hd hspan hchord).edge P i).val at heq
      rw [heq]
      simpa only [← hroot] using ownerRing_edge_boundary_or_root P z d hd hspan hchord i
    · simp [liftChain,hedge] at he
  root_nonzero := by
    intro _
    let ring := ownerRing P z d hd hspan hchord
    have heq : (ring.edge P (Fin.last d)).val=f.root P :=
      (ownerRing_last_edge P z d hd hspan hchord).trans hroot.symm
    rw [← heq,rawBoundary_eq_lift P C.coeff (ring.chain P) C.fill]
    change (if he : (ring.edge P (Fin.last d)).val∈(graph P).edgeSet then
      ring.chain P ⟨(ring.edge P (Fin.last d)).val,he⟩ else 0)=1
    rw [dite_eq_left (ring.edge P (Fin.last d)).property]
    exact ring.chain_edge P (Fin.last d)

/-- Rooted filling for every actual BBI face, including an empty cap when
its BB edge is already an edge of the original owner boundary. -/
theorem rootFilling_exists (L : RawInnerLabeling P) (f : BBIFace P) :
    Nonempty (RootFilling P f) := by
  by_cases hboundary : boundaryEdge P (f.root P)
  · refine ⟨⟨0,?_,?_,?_⟩⟩
    · intro g hg
      exact False.elim (hg rfl)
    · intro e he
      exact False.elim (he (by simp [rawBoundary,DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary]))
    · intro hn
      exact False.elim (hn hboundary)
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
    exact ⟨C.toRootFilling P f hroot⟩

def actualRootFilling (L : RawInnerLabeling P) (f : BBIFace P) : RootFilling P f :=
  Classical.choice (rootFilling_exists P L f)

theorem all_BBB_in_actual_root_caps (L : RawInnerLabeling P) :
    ∀ g : Face P, BBB P g → ∃ f : BBIFace P, (actualRootFilling P L f).coeff g≠0 := by
  obtain ⟨D⟩ := originFace_exists P
  exact root_caps_cover_all_BBB P (actualRootFilling P L) D

end
end DiskCovering.N18.Lower.Classification.ActualDisk
