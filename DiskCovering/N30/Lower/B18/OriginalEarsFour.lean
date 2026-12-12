module

public import DiskCovering.N30.Lower.B18.OriginalEarsCentral
meta import DiskCovering.N30.Lower.B18.OriginalEarsCentral

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem unused (whole : originalBlock M.root=Q M.diagram) (free : shellTriangles M.diagram=∅)
    {u v : Fin M.diagram.m} (uv : u≠v) (ud : u∈deepSites M.diagram.center) (vd : v∈deepSites M.diagram.center)
    {f : M.diagram.Face} (uf : u∈f.val) (vf : v∈f.val) : f∈Classification.EighteenEar.residual M P := by
  let D:=M.diagram
  refine Finset.mem_sdiff.mpr ⟨at_deep D ud uf,?_⟩
  rintro h
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨s,_,labels⟩:=Classification.B17Profile.Path.SeventeenProfile.third M P whole free i
  have onlyDeep (w : Fin D.m) (dw : w∈deepSites D.center) (iw : w∈(P.insideFace i).val) : w=s:=by
    rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at iw
    rcases iw with rfl|rfl|eq
    · exact ((Finset.mem_sdiff.mp dw).2 (Finset.mem_inter.mp (P.vertex_mem i)).2).elim
    · exact ((Finset.mem_sdiff.mp dw).2 (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2).elim
    · exact eq
  exact uv ((onlyDeep u ud uf).trans (onlyDeep v vd vf).symm)

/-- Across the three different deep edges the three other triangles together
with the original central triangle are all the unpaired faces. -/
theorem residual_bills_at (q cap : ℝ) (curve : ∀d : ℝ,0≤d → d≤1 → chordCapacity (-q) d+0.578*d^2≤cap) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=9)
    {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z}) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) :
    (∑ f∈Classification.EighteenEar.residual M P,(area f upperRadius+q*sector M.diagram (deepSites M.diagram.center) f))≤3*cap+4*q*Real.pi := by
  let D:=M.diagram
  have hz:=center.trans deep
  have tx : x∈t.val:=by rw [hz];simp
  have ty : y∈t.val:=by rw [hz];simp
  have tz : z∈t.val:=by rw [hz];simp
  have dx : x∈deepSites D.center:=center ▸ tx
  have dy : y∈deepSites D.center:=center ▸ ty
  have dz : z∈deepSites D.center:=center ▸ tz
  obtain ⟨a,at',xa,ya⟩:=other_triangle D t xy tx ty dx
  obtain ⟨b,bt,xb,zb⟩:=other_triangle D t xz tx tz dx
  obtain ⟨c,ct,yc,zc⟩:=other_triangle D t yz ty tz dy
  have identify {f : D.Face} (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) : f=t:=
    Subtype.ext ((face_vertices_of_three D.normalizedCover f xy xz yz xf yf zf).trans hz.symm)
  have ab : a≠b:=fun e=>at' (identify xa ya (e.symm ▸ zb))
  have ac : a≠c:=fun e=>at' (identify xa ya (e.symm ▸ zc))
  have bc : b≠c:=fun e=>bt (identify xb (e.symm ▸ yc) zb)
  have free:=Classification.EighteenEar.no_shell_face M P size hb.le whole
  have st:=unused M P whole free xy dx dy tx ty
  have sa:=unused M P whole free xy dx dy xa ya
  have sb:=unused M P whole free xz dx dz xb zb
  have sc:=unused M P whole free yz dy dz yc zc
  have sites:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at sites
  rw [←whole] at sites
  have card:=Classification.EighteenEar.residual_four M P size hb.le whole (by dsimp only [D] at sites; omega)
  have tab : t∉({a,b,c}:Finset D.Face):=by simp [Ne.symm at',Ne.symm bt,Ne.symm ct]
  have abc : a∉({b,c}:Finset D.Face):=by simp [ab,ac]
  have eq : {t,a,b,c}=Classification.EighteenEar.residual M P:=by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset st (Finset.insert_subset sa
      (Finset.insert_subset sb (Finset.singleton_subset_iff.mpr sc))))
    rw [card,Finset.card_insert_of_notMem tab,Finset.card_insert_of_notMem abc,Finset.card_pair bc]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have p:=side_bill_at D q cap curve hU.le center at' xy tx ty xa ya
  have py:=side_bill_at D q cap curve hU.le center bt xz tx tz xb zb
  have r:=side_bill_at D q cap curve hU.le center ct yz ty tz yc zc
  have s:=central_bill D xy xz yz t center tx ty tz
  rw [←eq,Finset.sum_insert tab,Finset.sum_insert abc,Finset.sum_pair bc]
  have closed : sector D (deepSites D.center) t=Real.pi:=by rw [sector_on,←center,Finset.inter_self,face_angles]
  dsimp only [deepBill] at s;rw [closed] at s ⊢
  linarith only [p,py,r,s]

theorem residual_bills (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=9)
    {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z}) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) :
    (∑ f∈Classification.EighteenEar.residual M P,deepBill M.diagram f)≤3*1.210+2*Real.pi := by
  have reserve:=residual_bills_at M P (1/2) 1.210 (fun d lo hi=>by
    have line:=chord_support ⟨0,0.578,-(1/2),1.210⟩ (by norm_num) (by native_decide) lo hi
    norm_num at line;linarith only [line]) hm hb whole size xy xz yz deep t center
  change (∑ f∈Classification.EighteenEar.residual M P,(area f upperRadius+(1/2)*sector M.diagram (deepSites M.diagram.center) f))≤_
  linarith only [reserve]

end
end DiskCovering.N30.Lower.B18.OriginalEars
