module

public import DiskCovering.N29.Lower.B17.K10.Single.Outer
public import DiskCovering.N29.Lower.Classification.AnnularApexEndpoints

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows inside_count)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Bridge.Classification.SeventeenBridgeCorner DiskCovering.N29.Lower.Classification.OriginalAngles
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

/-- All twelve original nonowner stars are complete. Summing them removes the
    shell-corner weights even where several SSO triangles share one owner. -/
theorem transfer (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) :
    (∑ f∈innerRows D,ownerAngle d f)+2*Real.pi =
      ∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i) := by
  let V:=Finset.univ\positiveOwners d
  let N:=innerAngle d
  let F:=innerRows D;let U:=D.labels.1;let B:=row D 2
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ e=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le e
  have ct:=inside_count A P hb hn short
  have count : V.card=12:=by
    have h:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    change V.card+(positiveOwners d).card=_ at h;rw [hb,Finset.card_univ,Fintype.card_fin] at h;omega
  have all : ∑ f∈U,N f=24*Real.pi:=by
    have z:=inner_total (D:=D) M
    change (∑ f∈U,N f)=(V.card:ℝ)*(2*Real.pi) at z
    rw [count] at z;norm_num at z ⊢;linarith only [z]
  have subset : F∪B⊆U := by
    intro f h;rcases Finset.mem_union.mp h with h|b
    · rcases Finset.mem_union.mp h with a|b <;> first | exact (Finset.mem_filter.mp a).1 | exact (Finset.mem_filter.mp b).1
    · exact (Finset.mem_filter.mp b).1
  have dis : Disjoint F B := by
    apply Finset.disjoint_left.mpr;intro f h b
    have k:=(Finset.mem_filter.mp b).2
    rcases Finset.mem_union.mp h with l|h
    · have m:=(Finset.mem_filter.mp l).2;omega
    · have m:=(Finset.mem_filter.mp h).2;omega
  have rest : ∑ f∈U\(F∪B),N f=0 := by
    apply Finset.sum_eq_zero;intro f hf
    obtain ⟨m,absent⟩:=Finset.mem_sdiff.mp hf
    have card:=(D.incidences.faces _ m).1
    have equal : f∩positiveOwners d=f := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      by_contra! missing
      have ranks : (f∩positiveOwners d).card=0 ∨ (f∩positiveOwners d).card=1 ∨ (f∩positiveOwners d).card=2:=by omega
      exact absent (by rcases ranks with k|k|k
                       · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,k⟩))
                       · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,k⟩))
                       · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,k⟩))
    have sub : f⊆positiveOwners d:=by intro x hx;exact (Finset.mem_inter.mp (by rwa [equal])).2
    simp [N,innerAngle,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  have both:=Finset.sum_sdiff (f:=N) subset
  rw [all,rest,Finset.sum_union dis,zero_add] at both
  have inner : (∑ f∈F,(N f+ownerAngle d f))=∑ _f∈F,Real.pi := Finset.sum_congr rfl (fun f h=>by
    have sides:=Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f) (Finset.inter_subset_left (s₁:=f) (s₂:=positiveOwners d))
    have eq : f\(f∩positiveOwners d)=f\positiveOwners d:=by ext x;simp
    rw [eq] at sides
    exact sides.trans (DiskCovering.N29.Lower.Classification.OriginalAngles.face D M (subset (Finset.mem_union_left _ h))))
  change F.card=22 at ct
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,ct] at inner
  have sources:= (enumerate D hb P A short).1
  have listed:=all_faces D hb E sources (outer_count D hb P A short)
  change _=B at listed
  rw [←listed,Finset.sum_image (face_injective E)] at both
  have apex (i : Slot) (hi : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) : N (K11.Classification.SeventeenEleven.Ear.Many.face E i)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i) := by
    have owned (k : Slot) : ownerAt D hb k∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have sub : K11.Classification.SeventeenEleven.Ear.Many.face E i\positiveOwners d={E.w i}:=by
      ext x
      rw [Finset.mem_sdiff,Finset.mem_singleton]
      change (x∈insert (E.w i) ((K11.Classification.SeventeenEleven.Ear.Many.ends (origins D hb) i).image (ownerAt D hb)) ∧
        x∉positiveOwners d) ↔ x=E.w i
      constructor
      · rintro ⟨m,notOwner⟩
        rcases Finset.mem_insert.mp m with eq | edge
        · exact eq
        · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp edge
          exact (notOwner (owned k)).elim
      · rintro rfl
        exact ⟨Finset.mem_insert_self _ _,E.non i hi⟩
    simp [N,innerAngle,sub]
  rw [Finset.sum_congr rfl apex] at both
  norm_num at inner
  change (∑ f∈F,ownerAngle d f)+2*Real.pi = _
  linarith only [inner,both]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
