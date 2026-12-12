module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Ledger
public import DiskCovering.N30.Lower.B17.Cuts.CutPrices

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadOuter
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open Classification.ShortCaps B17.Cuts.CutOwners B17.Cuts.CutPrices
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem mixed_edge {i : Fin D.B} (notPure : ¬IsOwnerFace D (face D i)) : face D i∈layer D (Q D) 1 := by
  let f:=face D i
  obtain ⟨z,hz,outZ⟩:=Finset.not_subset.mp notPure
  have pos:=Finset.card_pos.mpr (show (f.val∩Q D).Nonempty from ⟨z,Finset.mem_inter.mpr ⟨hz,mem_interiorSites.mpr outZ⟩⟩)
  obtain ⟨a,b,ne⟩:=boundary_labels D i
  have sub : ({O D i,O D (N D i)}:Finset _)⊆f.val\Q D:=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨a,out D i⟩,Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨b,out D _⟩)⟩
  have low:=Finset.card_le_card sub
  rw [Finset.card_pair ne] at low
  have sum:=Finset.card_sdiff_add_card_inter f.val (Q D)
  have tri:=f.card
  have one : (f.val∩Q D).card=1:=by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩

/-- A two-step outer ear uses its one pure face and a uniform upper bound on
its mixed chord face. Even after this whole-face debit the pair fits two
ordinary fees, giving the B18 ledger without branching on outer ear count. -/
theorem remainder (mix : MixedSpan D) (root : InteriorVertex D.center) (hU : D.rho<upperRadius)
    (E : Finset (Fin D.B)) (closed : ∀ i j,face D i=face D j → (i∈E ↔ j∈E)) :
    (∑ i∈E,DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.ownerCharge D i)+(∑ f∈E.image (assigned D),area f upperRadius)≤
      (E.card:ℝ)*(maximumArea+3/20) := by
  let T:=E.filter (starts D)
  let H:=T.biUnion (pair D)
  let t:=fun i=>DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.ownerCharge D i+area (assigned D i) upperRadius
  let fee:=maximumArea+3/20
  have part : H⊆E:=by
    intro j hj
    obtain ⟨i,hi,p⟩:=Finset.mem_biUnion.mp hj
    obtain ⟨ei,start⟩:=Finset.mem_filter.mp hi
    exact (closed j i (same_face D (tag D i start) p)).mpr ei
  have dis : (T:Set (Fin D.B)).PairwiseDisjoint (pair D):=by
    intro i hi j hj ne
    exact separate D (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ne
  have neq (i : Fin D.B) : i≠N D i:=fun e=>(boundary_labels D i).2.2 (congrArg (O D) e)
  have groups (i : Fin D.B) (hi : i∈T) : (∑j∈pair D i,t j)≤((pair D i).card:ℝ)*fee:=by
    have yes:=(Finset.mem_filter.mp hi).2
    let A:=tag D i yes
    have loc:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.ear_paid D hU A.link
    change (∑j∈({i,N D i}:Finset _),DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.ownerCharge D j)+(∑f∈({face D i}:Finset _),area f upperRadius)≤597/500 at loc
    rw [Finset.sum_pair (neq i),Finset.sum_singleton] at loc
    have spare:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.unused D hU A.x.val
    have same : face D (N D i)=face D i:=A.link.same
    rw [Finset.sum_pair (neq i),Finset.card_pair (neq i)]
    simp only [t,assigned,dite_eq_left yes,dite_eq_right (successor_off D yes),same]
    dsimp only [A] at spare
    change _≤(2:ℝ)*fee
    dsimp only [fee]
    linarith only [loc,spare,maximum_lower]
  have allH:=Finset.sum_le_sum (s:=T) groups
  rw [←Finset.sum_biUnion dis,←Finset.sum_mul,←Nat.cast_sum,←Finset.card_biUnion dis] at allH
  have single (i : Fin D.B) (hi : i∈E\H) : t i≤fee:=by
    obtain ⟨ei,off⟩:=Finset.mem_sdiff.mp hi
    have no : ¬IsOwnerFace D (face D i):=by
      intro pure
      obtain ⟨j,yes,eq⟩:=occurs D mix root i pure
      exact off (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨(closed i j eq).mp ei,yes⟩,
        Finset.mem_insert.mpr ((tag_indices D (tag D j yes) i eq).imp_right Finset.mem_singleton.mpr)⟩)
    have ns : ¬starts D i:=fun yes=>no (tag D i yes).link.pure
    obtain ⟨a,b,_⟩:=boundary_labels D i
    have loc:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.single_paid D i (face D i) hU (mixed_edge D no) a b
    change (∑j∈({i}:Finset _),DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.ownerCharge D j)+(∑f∈({face D i}:Finset _),area f upperRadius)≤fee at loc
    simpa only [t,assigned,dite_eq_right ns,Finset.sum_singleton] using loc
  have allS:=Finset.sum_le_sum (s:=E\H) single
  simp only [Finset.sum_const,nsmul_eq_mul] at allS
  have card : ((E\H).card:ℝ)+(H.card:ℝ)=(E.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card part
  have combine:=Finset.sum_sdiff part (f:=t)
  have result : (∑ i∈E,t i)≤(E.card:ℝ)*fee:=by
    linarith only [allH,allS,combine,congrArg (fun u : ℝ=>u*fee) card]
  rw [Finset.sum_image (fun x _ y _ h=>injective D mix root h),←Finset.sum_add_distrib]
  exact result

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadOuter
