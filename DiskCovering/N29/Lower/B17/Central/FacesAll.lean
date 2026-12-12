module

public import DiskCovering.N29.Lower.B17.Central.FaceOrder

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Bridge.Classification.SeventeenBridgeCorner B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q D.labels.1}

def faces (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (L : Labels D Q P hb) (size : P.size=10) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) :=
  select (outer E) (shellFace P size) (central L k p)

theorem full_faces (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) (hn : n=29)
    (sz : P.size=10) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (L : Labels D Q P hb) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (real : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.agrees L k p) :
    ∃ E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb, Finset.univ.image (faces E L sz k p)=D.labels.1 ∧ Function.Injective (faces E L sz k p) := by
  have short : K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have all:=(enumerate D hb P A short).1
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb all
  let O:=Finset.univ.image (outer E);let S:=Finset.univ.image (shellFace P sz);let C:=Finset.univ.image (central L k p)
  let F:=D.labels.1
  have count:=outer_count D hb P A short
  have outerEq : O=outerRows D:=outer_image E all count
  obtain ⟨si,sr⟩:=shell_original P sz full
  have coreEq : C=onBlock F Q:=central_image L k p real
  let rank:=fun f : Finset (Fin n)=>(f∩positiveOwners d).card
  have om {f} (h : f∈O) : f∈F ∧ 1<rank f:=Finset.mem_filter.mp (outerEq ▸ h)
  have sm {f} (h : f∈S) : f∈F ∧ rank f=1 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact Finset.mem_filter.mp (sr i)
  have cm {f} (h : f∈C) : f∈F ∧ rank f=0 := by
    obtain ⟨orig,sub⟩:=Finset.mem_filter.mp (coreEq ▸ h)
    refine ⟨orig,Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro i m;obtain ⟨fi,oi⟩:=Finset.mem_inter.mp m
    exact (Finset.mem_sdiff.mp (full ▸ sub fi)).2 oi
  have os : Disjoint O S:=Finset.disjoint_left.mpr (fun _ h h'=>by have a:= (om h).2;have b:=(sm h').2;omega)
  have oc : Disjoint O C:=Finset.disjoint_left.mpr (fun _ h h'=>by have a:= (om h).2;have b:=(cm h').2;omega)
  have sc : Disjoint S C:=Finset.disjoint_left.mpr (fun _ h h'=>by have a:= (sm h).2;have b:=(cm h').2;omega)
  have sCount : S.card=10:=by simp [S,Finset.card_image_of_injective _ si]
  have cCount : C.card=12:=by simp [C,Finset.card_image_of_injective _ (central_injective L k p)]
  have fCount : F.card=39:=by have h:=D.incidences.face_count;change F.card+(positiveOwners d).card+2=2*n at h;omega
  have cover : O∪S∪C=F := by
    apply Finset.eq_of_subset_of_card_le
    · intro f mem
      rcases Finset.mem_union.mp mem with ab|c
      · exact (Finset.mem_union.mp ab).elim (fun h=>(om h).1) (fun h=>(sm h).1)
      · exact (cm c).1
    · rw [fCount,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨oc,sc⟩),
        Finset.card_union_of_disjoint os,outerEq,count,sCount,cCount]
  have exactSet : Finset.univ.image (faces E L sz k p)=F:=(selected _ _ _).trans cover
  have card : (Finset.univ.image (faces E L sz k p)).card=(Finset.univ : Finset (Fin 39)).card:=by rw [exactSet,fCount];simp
  exact ⟨E,exactSet,fun i j eq=>Finset.card_image_iff.mp card (Finset.mem_univ i) (Finset.mem_univ j) eq⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
