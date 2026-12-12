module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Exclusive
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Receiver
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)

theorem cut_at (hb : M.diagram.B=18) (hm : M.diagram.m=30)
    (span : Classification.ShortCaps.MixedSpan M.diagram) (f : Subscribers M.diagram) (k : Fin M.diagram.B)
    (ear : Ear M.diagram f.val k) (s : Fin P.size) (hs : P.vertex s∈f.val.val) :
    ∃ j : Fin (width M P whole s),atom M P whole s j=f.val ∧ jump M P whole s j=2 ∧
      1≤width M P whole s ∧ width M P whole s≤3:=by
  let D:=M.diagram
  obtain ⟨⟨a,b⟩,key⟩:=(entries M P whole).surjective f
  have e : atom M P whole a b=f.val:=congrArg Subtype.val key
  have labels:=(atom_incidence M P whole a b).1
  rw [←e,labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hs
  have inside : P.vertex s∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  have sa : s=a:=P.vertex.injective (hs.resolve_right (fun h=>h.elim (fun eq=>out D _ (eq ▸ inside))
    (fun eq=>out D _ (eq ▸ inside))))
  subst a
  have step : jump M P whole s b=2:=by
    rcases jump_shape_of_span M P whole span s b with ⟨_,_,plain⟩|⟨two,_,_⟩
    · exact (single_no_ear D f.property (plain.trans e) ear.pure ear.linked).elim
    · exact two
  let U:=(Finset.univ : Finset (Fin (width M P whole s))).erase b
  have units:=Finset.sum_le_sum (s:=U) (f:=fun _=>(1:ℕ)) (g:=jump M P whole s) (fun v _=>by
    unfold jump;split <;> decide)
  have lower : width M P whole s-1≤∑ j∈U,jump M P whole s j:=by
    have hcard : width M P whole s - 1 = ∑ _ ∈ U, (1 : ℕ) := by
      simp [U, Finset.card_erase_of_mem (Finset.mem_univ b)]
    exact hcard.le.trans units
  have sum:=Finset.sum_erase_add Finset.univ (jump M P whole s) (Finset.mem_univ b)
  change (∑ j∈U,jump M P whole s j)+jump M P whole s b=∑j,jump M P whole s j at sum
  rw [step,←Planar.B18Actual.RunGeometry.sum_steps] at sum
  have upper:=(Planar.B18Actual.RunGeometry.prefix_cap_of_span M P whole ⟨by omega,hb.le⟩ hm.le span s _ le_rfl).1
  change Planar.B18Actual.RunGeometry.steps M P whole s≤4 at upper
  have pos:=b.isLt
  exact ⟨b,e,step,by omega,by omega⟩

/-- The outside walk is retained in full. A shell receiving a cut can have
one, two, or three original SOO faces in this walk. The other two outside
faces are the two SSO faces at its ends. -/
def ExteriorStar {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) : Prop :=
  ∃ z : Fin M.diagram.B,Touch M.diagram A z ∧ ∃ i j s : Fin P.size,
    spokes M P z={i} ∧ P.support i=O M.diagram z ∧
    ((finRotate P.size j=i ∧ s=i) ∨ (finRotate P.size i=j ∧ s=j)) ∧
    (∃ b : Fin (width M P whole s), (atom M P whole s b=A.x.val ∨ atom M P whole s b=A.y.val) ∧
      jump M P whole s b=2) ∧
    1≤width M P whole s ∧ width M P whole s≤3 ∧
    let T:=B15.PositiveCells.ShellFan.star M P whole s
    angleAt (P.vertex s) (P.insideFace i)+angleAt (P.vertex s) (P.insideFace j)+
      (∑ b,angleAt (P.vertex s) (T.face b))=2*Real.pi ∧
    ∀ (b c : Fin (width M P whole s)),b.val+1=c.val →
    let D:=M.diagram;let k:=right M P whole s b
    angleAt (O D k) (atom M P whole s b)+angleAt (O D k) (atom M P whole s c)=
      eta D k (left M P whole s b)+eta D k (right M P whole s c)

theorem exterior_star (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (hk : P.size=9) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center)
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) : ExteriorStar M P whole A:=by
  let D:=M.diagram
  obtain ⟨z,touch,i,j,s,sp,support,side,core,x,dx,li,lj⟩:=exclusive_pair M P hm hb two whole hk t center A
  have one : (spokes M P z).card=1:=by rw [sp,Finset.card_singleton]
  obtain ⟨v,sv,_,cut,_⟩:=single_patch M P whole A z touch one
  have vi : v=i:=Finset.singleton_inj.mp (sv.symm.trans sp)
  subst v
  have side' : s=i ∨ s=finRotate P.size i:=side.elim (fun h=>Or.inl h.2) (fun h=>Or.inr (h.2.trans h.1.symm))
  have cutS : P.vertex s∈A.x.val.val ∨ P.vertex s∈A.y.val.val:=by
    have atPoint (f : Subscribers D) {u : Fin P.size} (e : f.val.val∩Q D={P.vertex u}) :
        P.vertex u∈f.val.val:= (Finset.mem_inter.mp (e.symm ▸ Finset.mem_singleton_self _)).1
    rcases side' with rfl|rfl <;> rcases cut with ⟨a,b,_⟩|⟨a,b,_⟩
    · exact Or.inl (atPoint _ a)
    · exact Or.inr (atPoint _ a)
    · exact Or.inr (atPoint _ b)
    · exact Or.inl (atPoint _ b)
  have limits : (∃ b : Fin (width M P whole s),(atom M P whole s b=A.x.val ∨ atom M P whole s b=A.y.val) ∧
      jump M P whole s b=2) ∧ 1≤width M P whole s ∧ width M P whole s≤3:=by
    rcases cutS with h|h
    · obtain ⟨b,e,two',low,up⟩:=cut_at M P whole hb hm span A.x A.i A.first s h
      exact ⟨⟨b,Or.inl e,two'⟩,low,up⟩
    · obtain ⟨b,e,two',low,up⟩:=cut_at M P whole hb hm span A.y A.j A.second s h
      exact ⟨⟨b,Or.inr e,two'⟩,low,up⟩
  let T:=B15.PositiveCells.ShellFan.star M P whole s
  let O':=Finset.univ.image T.face
  let K: Finset D.Face:={P.insideFace i,P.insideFace j}
  have separate : i≠j:=by
    rintro rfl
    have ne:=P.consecutive_ne D.normalizedCover i
    exact side.elim (fun h=>ne (congrArg P.vertex h.1.symm)) (fun h=>ne (congrArg P.vertex h.1.symm))
  have inj:=Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole (Classification.EighteenEar.no_shell_face M P hk hb.le whole)
  have dis : Disjoint K O':=by
    apply Finset.disjoint_left.mpr
    intro f fk fo
    obtain ⟨k,_,e⟩:=Finset.mem_image.mp fo
    rcases Finset.mem_insert.mp fk with fi|fj
    · exact T.face_allowed k ((e.trans fi).symm ▸ P.inside_subset i)
    · exact T.face_allowed k ((e.trans (Finset.mem_singleton.mp fj)).symm ▸ P.inside_subset j)
  have subset : B16.StarFaceGeometry.star D.center (P.vertex s)⊆K∪O':=by
    intro f hf
    have h:=(mem_star _ _).mp hf
    by_cases sub : f.val⊆originalBlock M.root
    · have atCore:=core f ((core_iff D f).mpr (by change f.val ⊆ Q M.diagram; rw [←whole]; exact sub)) h
      exact Finset.mem_union_left _ (Finset.mem_insert.mpr (atCore.imp_right Finset.mem_singleton.mpr))
    · obtain ⟨k,eq⟩:=T.face_complete f sub h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq⟩)
  have angle:=all_angles D.normalizedCover (mem_interiorSites.mp (by change P.vertex s ∈ Q M.diagram; rw [←whole]; exact (Finset.mem_inter.mp (P.vertex_mem s)).1)) subset
  rw [Finset.sum_union dis,Finset.sum_pair (inj.ne separate),Finset.sum_image T.face.injective.injOn] at angle
  exact ⟨z,touch,i,j,s,sp,support,side,limits.1,limits.2.1,limits.2.2,angle,receiver_turn M P whole span s⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
