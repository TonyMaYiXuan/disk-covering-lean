module

public import DiskCovering.N29.Lower.B16.Ear.TenConnected
public import DiskCovering.N29.Lower.B17.Bridge.Orient
meta import DiskCovering.N29.Lower.B16.Ear.TenConnected
meta import DiskCovering.N29.Lower.B17.Bridge.Orient

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed base body fromSlot rimRow toSlot)
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem own (j : Fin 15) : survivor D hb i j∈positiveOwners d :=
  (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem names : Function.Injective (survivor D hb i) :=
  (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.comp ((show ∀ s:Slot,Function.Injective (fromSlot s) by unfold Function.Injective;native_decide) i)

theorem labels (j : Fin 15) :
    ({survivor D hb i j,survivor D hb i (j+1),R.w j}:Finset (Fin n))=rimRow D hb i R.w j := by
  ext z;simp [rimRow,base,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.key,survivor,toSlot,or_comm,or_assoc]

/-- A clipped owner without a supporting SSO has one nonowner neighbor in the two SOOs. -/
theorem common (A : Autonomous d m r D.labels Q) (H : Observed D Q hb P i R)
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (j : Fin 15) (silent : j∈quiet hb i P) : R.w (j-1)=R.w j := by
  let v:=survivor D hb i;let w:=R.w j;let E:Finset (Fin n):={v j,w};let L:=rimRow D hb i R.w
  have wout : w∉positiveOwners d:=R.outside j
  have vw : v j≠w:=fun e=>wout (e ▸ own j)
  have ori:=R.face j
  have es : E⊆L j := by
    change E⊆rimRow D hb i R.w j
    rw [←labels j]
    simp [E,v,w,Finset.insert_subset_iff]
  have nr : E∉rimEdges D.labels.2 := by
    rintro hit;obtain ⟨g,gr,ge⟩:=Finset.mem_image.mp hit
    obtain ⟨s,_,sg⟩:=Finset.mem_image.mp ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2 ▸ gr)
    have wor : w∈({g.1,g.2}:Finset (Fin n)):=ge.symm ▸ Finset.mem_insert_of_mem (b := v j) (Finset.mem_singleton_self w)
    rw [←sg] at wor
    rcases Finset.mem_insert.mp wor with wa|wb
    · exact wout (wa.symm ▸ ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact wout ((Finset.mem_singleton.mp wb).symm ▸ ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have count:=D.incidences.recurs.edge_incidence ori es (by simp [E,vw])
  change (D.labels.1.filter (fun f=>E⊆f)).card=(if E∈rimEdges D.labels.2 then 1 else 2) at count
  rw [ite_eq_right nr] at count
  obtain ⟨x,mx,y,my,xy⟩:=Finset.one_lt_card.mp (show 1<(D.labels.1.filter (fun f=>E⊆f)).card by omega)
  have pick : ∃ f∈D.labels.1,E⊆f ∧ f≠L j := by
    by_cases q : x=L j
    · exact ⟨y,(Finset.mem_filter.mp my).1,(Finset.mem_filter.mp my).2,fun a=>xy (q.trans a.symm)⟩
    · exact ⟨x,(Finset.mem_filter.mp mx).1,(Finset.mem_filter.mp mx).2,q⟩
  obtain ⟨f,ff,sub,other⟩:=pick
  have vIn:=sub (Finset.mem_insert_self _ _)
  have wIn:=sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have vOwn : v j∈positiveOwners d:=own j
  have missed : v j∉Finset.univ.image P.supporter:=(Finset.mem_filter.mp silent).2
  have isTwo : f∈row D 2 := by
    by_contra no
    have notEar:f≠triangle D hb i:=fun eq=>wout ((Finset.mem_filter.mp
      (one.2.1.symm ▸ Finset.mem_singleton_self (triangle D hb i) : triangle D hb i∈B17.K10.Classification.SeventeenTen.BridgeEars.allOwner D)).2 (eq ▸ wIn))
    have bodyMem : f∈body D hb i:=Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨notEar,ff⟩,no⟩
    rcases Finset.mem_union.mp (H.cells.symm ▸ bodyMem) with core|shell
    · exact Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp core).2 vIn) vOwn
    · obtain ⟨t,_,ht⟩:=Finset.mem_image.mp shell
      have owns : v j∈outerFace P t∩positiveOwners d:=Finset.mem_inter.mpr ⟨ht.symm ▸ vIn,vOwn⟩
      have same:=Finset.mem_singleton.mp ((outer_clip P A t).2 ▸ owns)
      exact missed (same.symm ▸ Finset.mem_image_of_mem P.supporter (Finset.mem_univ _))
  obtain ⟨k,_,fk⟩:=Finset.mem_image.mp (R.source ▸ isTwo)
  have m₁:=fk.symm ▸ vIn
  have m₂:=fk.symm ▸ wIn
  rw [←labels k] at m₁ m₂
  have vtag (s:Fin 15) : w≠v s:=fun h=>wout (h.symm ▸ own s)
  have wtag : v j≠R.w k:=fun h=>R.outside k (h ▸ vOwn)
  simp only [Finset.mem_insert,Finset.mem_singleton] at m₁ m₂
  have left : j=k ∨ j=k+1 := by rcases m₁ with one|two|w <;> first | exact Or.inl (names one) | exact Or.inr (names two) | exact (wtag w).elim
  have value : w=R.w k := by rcases m₂ with one|two|w <;> first | exact (vtag _ one).elim | exact (vtag _ two).elim | exact w
  rcases left with same|same
  · exact (other (fk.symm.trans (congrArg L same.symm))).elim
  · have kj:k=j-1:=by rw [same];abel
    simpa only [←kj] using value.symm
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
