module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.RetainedAngles

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r)

def kept {span : MixedSpan D} (A : TwoCuts D span) : Finset (Fin D.B):=
  Finset.univ\{N D A.i,N D A.j}
def remaining : Finset D.Face:=(Finset.univ : Finset D.Face)\layer D (Q D) 0

def angles {span : MixedSpan D} (A : TwoCuts D span) (w : Fin D.m→ℝ) (v : Fin D.B→ℝ) (f : D.Face):=
  (∑s∈Q D,w s*angleAt s f)+∑s∈kept D A,v s*angleAt (O D s) f

theorem angle_sum (hU : D.rho<upperRadius) {span : MixedSpan D} (A : TwoCuts D span)
    (w : Fin D.m→ℝ) (v : Fin D.B→ℝ) :
    (∑f∈remaining D,angles D A w v f)=(∑s∈Q D,w s)*(2*Real.pi)+
      ∑s∈kept D A,v s*(eta D s (left D A s)+eta D s (right D A s)):=by
  have inner (s : Fin D.m) (inQ : s∈Q D) : (∑f∈remaining D,angleAt s f)=2*Real.pi:=by
    apply all_angles D.normalizedCover (mem_interiorSites.mp inQ)
    intro f incident
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro bad
    have count:=(Finset.mem_filter.mp bad).2
    have support : s∈f.val∩Q D:=Finset.mem_inter.mpr ⟨(mem_star f s).mp incident,inQ⟩
    exact (Finset.card_pos.mpr ⟨s,support⟩).ne' count
  have out (s : Fin D.B) (h : s∈kept D A) :
      (∑f∈remaining D,angleAt (O D s) f)=eta D s (left D A s)+eta D s (right D A s):=by
    have skip:=(Finset.mem_sdiff.mp h).2
    exact original D hU A s (fun e=>skip (by simp [e])) (fun e=>skip (by simp [e]))
  unfold angles
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=remaining D) (t:=Q D),Finset.sum_comm (s:=remaining D) (t:=kept D A),
    Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun s h=>by rw [←Finset.mul_sum,inner s h])
  · exact Finset.sum_congr rfl (fun s h=>by rw [←Finset.mul_sum,out s h])

def trace (fee : Fin D.m×Fin D.m→ℝ) (f : D.Face):=∑e∈directedEdges (positiveTriangle f),fee e

private theorem three_edges {V : Type} [DecidableEq V] {G : SimpleGraph V} (t : Triangle V) (tv : t.Valid G)
    {a b c : V} (ab : a≠b) (bc : b≠c) (ac : a≠c)
    (u : (a,b)∈directedEdges t) (v : (b,c)∈directedEdges t) (w : (c,a)∈directedEdges t) :
    directedEdges t={(a,b),(b,c),(c,a)}:=by
  have abc : (a,b)∉({(b,c),(c,a)}:Finset (V×V)):=by simp [ab,ac]
  have bca : (b,c)≠(c,a):=fun h=>bc (congrArg Prod.fst h)
  have tab : (t.a,t.b)∉({(t.b,t.c),(t.c,t.a)}:Finset (V×V)):=by simp [tv.1.ne,tv.2.2.ne.symm]
  have tbc : (t.b,t.c)≠(t.c,t.a):=fun h=>tv.2.1.ne (congrArg Prod.fst h)
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset u (Finset.insert_subset v (Finset.singleton_subset_iff.mpr w)))
  rw [directedEdges,Finset.card_insert_of_notMem tab,Finset.card_pair tbc,Finset.card_insert_of_notMem abc,Finset.card_pair bca]

def ringSum {span : MixedSpan D} (A : TwoCuts D span) (value : Fin D.B→Fin D.B→ℝ):=
  (∑j∈(Finset.univ : Finset (Fin D.B))\slots D A.i A.j,value j (N D j))+
    value A.i (N D (N D A.i))+value A.j (N D (N D A.j))

theorem side_sum {span : MixedSpan D} (A : TwoCuts D span) (fee : Fin D.m×Fin D.m→ℝ)
    (skew : ∀e,fee e+fee e.swap=0) :
    (∑f∈remaining D,trace D fee f)=ringSum D A (fun j k=>fee (O D j,O D k)):=by
  let F:=trace D fee;let g:=fun j=>fee (O D j,O D (N D j))
  have total:=sum_faces_eq_boundary (Finset.univ : Finset D.Face) (fun f=>directedEdges (positiveTriangle f)) fee
    (fun f _ h _ e l r=>directed_edge_unique D.normalizedCover f h e l r) (fun e _=>skew e)
  rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half,
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image (fun i _ j _ e=>D.boundary.owner_injective (congrArg Prod.fst e))] at total
  change (∑f,F f)=∑j,g j at total
  have erase:=Finset.sum_sdiff (Finset.subset_univ (layer D (Q D) 0)) (f:=F)
  change (∑f∈remaining D,F f)+(∑f∈layer D (Q D) 0,F f)=∑f,F f at erase
  rw [A.original,Finset.sum_pair A.distinct] at erase
  have earTrace {f : Subscribers D} {i : Fin D.B} (e : Ear D f.val i) :
      F (Classification.BoundaryFacePrices.face D i)=g i+g (N D i)-fee (O D i,O D (N D (N D i))):=by
    let a:=O D i;let b:=O D (N D i);let c:=O D (N D (N D i))
    have ab : a≠b:=(boundary_labels D i).2.2
    have bc : b≠c:=(boundary_labels D (N D i)).2.2
    have ac : a≠c:=e.distinct
    let t:=positiveTriangle (Classification.BoundaryFacePrices.face D i)
    have tv:=positiveTriangle_valid D.normalizedCover (Classification.BoundaryFacePrices.face D i)
    have hc : c∈t.vertices:=by rw [positiveTriangle_vertices];rw [←e.same];exact (boundary_labels D (N D i)).2.1
    obtain ⟨ne,last⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges tv (directed D i) hc ac.symm bc.symm
    have shape:=three_edges t tv ab bc ac (directed D i) ne last
    change (∑u∈directedEdges t,fee u)=_
    rw [shape,Finset.sum_insert (by simp [ab,ac]),Finset.sum_pair (show (b,c)≠(c,a) from fun h=>bc (congrArg Prod.fst h))]
    have msg:=skew (c,a)
    change fee (c,a)+fee (a,c)=0 at msg
    change fee (a,b)+(fee (b,c)+fee (c,a))=fee (a,b)+fee (b,c)-fee (a,c)
    linarith only [msg]
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff;rw [A.lx,A.ly] at dis
  have non (j : Fin D.B) : j≠N D j:=fun h=>(boundary_labels D j).2.2 (congrArg (O D) h)
  have cycle:=Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=g)
  rw [show (∑j∈slots D A.i A.j,g j)=g A.i+g (N D A.i)+(g A.j+g (N D A.j)) by
    rw [slots,Finset.sum_union dis,Finset.sum_pair (non A.i),Finset.sum_pair (non A.j)]] at cycle
  dsimp only [ringSum]
  change (∑f∈remaining D,F f)=(∑j∈Finset.univ\slots D A.i A.j,g j)+_+_
  linarith only [total,erase,cycle,earTrace A.first,earTrace A.second]

def wedge (i j : Fin D.B):=cross (D.center (O D i)) (D.center (O D j))/(2*upperRadius^2)

theorem area_sum {span : MixedSpan D} (A : TwoCuts D span) :
    (∑f∈remaining D,area f upperRadius)=ringSum D A (wedge D):=by
  let g:=fun j=>wedge D j (N D j)
  have total : (∑f : D.Face,area f upperRadius)=∑j,g j:=by
    change (∑f : D.Face,area f upperRadius)=∑j,edgeCross D j/(2*upperRadius^2)
    rw [Classification.B17Profile.Outer.SeventeenProfile.total,←Finset.sum_div]; rfl
  have erase:=Finset.sum_sdiff (Finset.subset_univ (layer D (Q D) 0)) (f:=fun f=>area f upperRadius)
  change (∑f∈remaining D,area f upperRadius)+(∑f∈layer D (Q D) 0,area f upperRadius)=_ at erase
  rw [A.original,Finset.sum_pair A.distinct] at erase
  have unit {f : Subscribers D} {i : Fin D.B} (e : Ear D f.val i) :
      area (Classification.BoundaryFacePrices.face D i) upperRadius=g i+g (N D i)-wedge D i (N D (N D i)):=by
    dsimp only [g,wedge];rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr (by simpa only [mul_comm] using ear_identity D e)
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff;rw [A.lx,A.ly] at dis
  have non (i : Fin D.B) : i≠N D i:=fun e=>(boundary_labels D i).2.2 (congrArg (O D) e)
  have all:=Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=g)
  rw [show (∑i∈slots D A.i A.j,g i)=g A.i+g (N D A.i)+(g A.j+g (N D A.j)) by
    rw [slots,Finset.sum_union dis,Finset.sum_pair (non A.i),Finset.sum_pair (non A.j)]] at all
  change (∑f∈remaining D,area f upperRadius)=(∑j∈Finset.univ\slots D A.i A.j,g j)+_+_
  linarith only [total,erase,all,unit A.first,unit A.second]

/-- A single set of vertex prices and opposite signed edge prices on the
retained original diagram. Every internal edge is paid twice with opposite
signs, including each deep-deep, deep-shell, shell-shell and shell-owner edge. -/
theorem ledger (hU : D.rho<upperRadius) {span : MixedSpan D} (A : TwoCuts D span)
    (w : Fin D.m→ℝ) (v : Fin D.B→ℝ) (fee : Fin D.m×Fin D.m→ℝ) (skew : ∀e,fee e+fee e.swap=0) :
    (∑f∈remaining D,(area f upperRadius+angles D A w v f+trace D fee f))=
      ringSum D A (wedge D)+ringSum D A (fun j k=>fee (O D j,O D k))+
      (∑s∈Q D,w s)*(2*Real.pi)+∑s∈kept D A,v s*(eta D s (left D A s)+eta D s (right D A s)):=by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,area_sum D A,angle_sum D hU A w v,side_sum D A fee skew]
  ring

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained
