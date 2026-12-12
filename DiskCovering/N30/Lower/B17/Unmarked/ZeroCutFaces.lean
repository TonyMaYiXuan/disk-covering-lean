module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutLedger
public import DiskCovering.N30.Lower.B18.Caps.Quad.Cut

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.ShortSeparator B18.Planar.B18Actual B18.K10.B18Actual.TenCuts Cuts.CutGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients

private theorem generic_rim_10 (k : Fin 10) (h : k=2 ∨ k=3) :
    ProperChord k ∧ ¬(k= -2 ∨ k= -3) ∧ 1∈middle k ∧
    (-1:Fin 10)∉middle k ∧ k+1∉middle k ∧
    (-1:Fin 10)≠0 ∧ (-1:Fin 10)≠k ∧ k+1≠0 ∧ k+1≠k ∧
    k≠0 ∧ k≠ -1 ∧ k+1≠ -1:=by rcases h with rfl|rfl <;> decide

private theorem generic_rim_11 (k : Fin 11) (h : k=2 ∨ k=3) :
    ProperChord k ∧ ¬(k= -2 ∨ k= -3) ∧ 1∈middle k ∧
    (-1:Fin 11)∉middle k ∧ k+1∉middle k ∧
    (-1:Fin 11)≠0 ∧ (-1:Fin 11)≠k ∧ k+1≠0 ∧ k+1≠k ∧
    k≠0 ∧ k≠ -1 ∧ k+1≠ -1:=by rcases h with rfl|rfl <;> decide

private theorem three_props_10 :
    (3:Fin 10).val=3 ∧ (2:Fin 10)∈middle 3 ∧ (1:Fin 10)≠2 := by decide

private theorem three_props_11 :
    (3:Fin 11).val=3 ∧ (2:Fin 11)∈middle 3 ∧ (1:Fin 11)≠2 := by decide

variable {n : ℕ} [NeZero n]

private theorem generic_rim (k : Fin n) (size:n=10 ∨ n=11) (h : k=2 ∨ k=3) :
    ProperChord k ∧ ¬(k= -2 ∨ k= -3) ∧ 1∈middle k ∧
    (-1:Fin n)∉middle k ∧ k+1∉middle k ∧
    (-1:Fin n)≠0 ∧ (-1:Fin n)≠k ∧ k+1≠0 ∧ k+1≠k ∧
    k≠0 ∧ k≠ -1 ∧ k+1≠ -1:=by
  rcases size with rfl|rfl
  · convert generic_rim_10 k h
  · convert generic_rim_11 k h

open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- Of the two genuine triangles on the middle chord, odd boundary incidence puts
exactly one outside the cut. It contains both middle endpoints. -/
theorem middle_face {i : Fin M.diagram.B} {m : ℕ} (W : Classification.ThreeEdge.Cut D i (path D i m)) :
    ∃f : M.diagram.Face,W.p∈f.val ∧ W.s∈f.val ∧ f∉Classification.ThreeEdge.capFaces D W:=by
  let e:=edgeOfAdjacent W.middle.symm
  let F:=Finset.univ.filter fun f:M.diagram.Face=>W.p∈f.val ∧ W.s∈f.val
  have count:F.card=2:=interior_pair_faces_card M.diagram.normalizedCover (mem_interiorSites.mp W.p_inside) W.middle
  obtain ⟨g,f,ne,full⟩:=Finset.card_eq_two.mp count
  have both {f : M.diagram.Face} (h:f∈F) := (Finset.mem_filter.mp h).2
  have hg:=both (show g∈F by rw [full];simp)
  have hf:=both (show f∈F by rw [full];simp)
  by_cases f0 : f∈Classification.ThreeEdge.capFaces D W
  · by_cases g0 : g∈Classification.ThreeEdge.capFaces D W
    · have unit : ∀v : ZMod 2,v≠0→v=1:=by decide
      have oneF:=unit _ (Finset.mem_filter.mp f0).2
      have oneG:=unit _ (Finset.mem_filter.mp g0).2
      have iq : e.val⊆Q D:=Finset.insert_subset_iff.mpr ⟨W.s_inside,Finset.singleton_subset_iff.mpr W.p_inside⟩
      have nf : ∀f:M.diagram.Face,touch f e ↔ W.p∈f.val ∧ W.s∈f.val:=by
        intro u
        change ({W.s,W.p}:Finset _)⊆u.val ↔ _
        simp [Finset.insert_subset_iff,and_comm]
      have hits : (Finset.univ.filter fun u:M.diagram.Face=>touch u e)=F:=by ext u;simp [F,nf]
      have edge:=Classification.ThreeEdge.cap_edge D W e
      rw [Classification.ThreeEdge.interior_chain D W e iq,edgeCoefficient_eq_filter,hits,full,Finset.sum_pair ne,
        oneG,oneF] at edge
      exfalso
      have vanish : (1:ZMod 2)+1=0:=by decide
      rw [vanish] at edge
      simp [e,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains.atom] at edge
    · exact ⟨g,hg.1,hg.2,g0⟩
  · exact ⟨f,hf.1,hf.2,f0⟩

variable (size:n=10 ∨ n=11) (hkN:P.size=n)

include whole size in
/-- Adjacent original collar triangles at the two extreme owners and the actual
opposite middle triangle give the three distinct charged faces. -/
theorem original_cut (hm : M.diagram.m=30) (hb : M.diagram.B=17) (r k : Fin n) (width : k=2 ∨ k=3)
    (i : Fin M.diagram.B) (m : ℕ) (lo : 1≤m) (hi : m≤8) (e : VoronoiAdjacent M.diagram.center
      (vertex M P hkN r 0) (vertex M P hkN r k)) (f j : M.diagram.Face)
    (left : f.val={vertex M P hkN r (-1),vertex M P hkN r 0,O D i})
    (right : j.val={vertex M P hkN r k,vertex M P hkN r (k+1),O D (path D i m)})
    : ∃(W : Classification.ThreeEdge.Cut D i (path D i m)) (g : M.diagram.Face),
      O D i∈f.val ∧ W.p∈f.val ∧ W.p∈g.val ∧ W.s∈g.val ∧ W.s∈j.val ∧ O D (path D i m)∈j.val ∧
      f≠g ∧ f≠j ∧ g≠j ∧ Disjoint ({f,g,j}:Finset _) (Classification.ThreeEdge.capFaces D W) ∧
      (∀t∈({f,g,j}:Finset _),2≤(t.val∩Q D).card) ∧ (Classification.ThreeEdge.insideSites D W).Nonempty ∧
      m+2*k.val≤(Classification.ThreeEdge.capFaces D W).card+1:=by
  let v:=vertex M P hkN r
  have shell (q : Fin n) : v q∈shellSites M.diagram.center:=B18.K10.B18Actual.TenCuts.site_mem M P hkN (r+q)
  have core (q : Fin n) : v q∈Q D:=(Finset.mem_filter.mp (shell q)).1
  have inj:Function.Injective v:=vertex_inj M P hkN r
  have info:=generic_rim k size width
  obtain ⟨proper,positive,private_one,offL,offR,l0,lk,r0,rk,k0,kl,rl⟩:=info
  let to_:=path D i m
  have leftRod:VoronoiAdjacent M.diagram.center (O D i) (v 0):=Classification.ShortCaps.original_pair D
    (fun h=>out D i (h.symm ▸ core 0)) (by rw [left]; simp) (by rw [left]; simp [v])
  have rightRod:VoronoiAdjacent M.diagram.center (v k) (O D to_):=Classification.ShortCaps.original_pair D
    (fun h=>out D to_ (h ▸ core k)) (by rw [right]; simp [v]) (by rw [right]; simp [to_])
  let W:Classification.ThreeEdge.Cut D i (path D i m):=⟨⟨v 0,v k,leftRod,e,rightRod⟩,core 0,core k⟩
  have long:=Classification.ThreeEdge.ten_edges D (b:=M.diagram.B-m) (by omega) (M.diagram.rho_lt.trans radius_lt_upperRadius) W.toChain
  have two:=Cuts.CutPrices.seventeen M hm.le hb W (by omega) (by omega)
  let side:Cuts.CutGeometry.ShellSide D:=⟨i,m,W,shell 0,shell k,two,Classification.ThreeEdge.deep_free D W two⟩
  have eq:side.base=edgeOfAdjacent e:=by
    apply Subtype.ext
    change ({v k,v 0}:Finset _)={v 0,v k}
    exact Finset.pair_comm _ _
  have S:=B18.K10.B18Actual.TenCuts.sector_of_all M P hkN r (size.elim Or.inl (fun e=>Or.inr (Or.inl e))) whole k proper e side eq
  have near:= (S.resolve_right (fun h=>positive h.1)).2
  have orig (z : Fin n) : v z∈Classification.ThreeEdge.insideSites D W ↔ z∈middle k:=by
    change _∈Classification.ThreeEdge.insideSites D side.C ↔ _
    rw [←near,Finset.mem_filter]
    simp [v]
  have escape {x : Fin n} {f : M.diagram.Face} (vm : v x∈f.val) (x0 : x≠0) (xk : x≠k) (bad : x∉middle k) :
      f∉Classification.ThreeEdge.capFaces D W:=by
    intro inF
    exact bad ((orig _).mp (Finset.mem_filter.mpr ⟨core x,inj.ne x0,inj.ne xk,f,inF,vm⟩))
  have may (s : Fin n) (j : Fin M.diagram.B) : v s≠O D j:=fun h=>out D j (h ▸ core s)
  have notF:=escape (left.symm ▸ Finset.mem_insert_self _ _) l0 lk offL
  have notJ:=escape (show v (k+1)∈j.val by rw [right];simp [v]) r0 rk offR
  obtain ⟨g,pg,sg,notG⟩:=middle_face M W
  have miss {x y z : Fin n} (xy:x≠y) (xz:x≠z) (a:Fin M.diagram.B):v x∉({v y,v z,O D a}:Finset _):=by
    simp [inj.ne xy,inj.ne xz,may]
  have fg:f≠g:=by rintro rfl;exact miss kl k0 i (left ▸ sg)
  have gj:g≠j:=by rintro rfl;exact miss k0.symm r0.symm to_ (right ▸ pg)
  have fj:f≠j:=by rintro rfl;exact miss k0.symm r0.symm to_ (right ▸ (show v 0∈f.val by rw [left];simp [v]))
  have pairs {d : M.diagram.Face} {x y : Fin n} (ne : x≠y) (xv:v x∈d.val) (yv:v y∈d.val) : 2≤(d.val∩Q D).card:=by
    have sub : ({v x,v y}:Finset _)⊆d.val∩Q D:=Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨xv,core _⟩,Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨yv,core _⟩)⟩
    have size:=Finset.card_le_card sub
    simpa only [Finset.card_pair (inj.ne ne)] using size
  have first:= (orig 1).mpr private_one
  refine ⟨W,g,left.symm ▸ by simp,left.symm ▸ by simp [W,v],pg,sg,right.symm ▸ by simp [W,v],right.symm ▸ by simp,
    fg,fj,gj,?_,?_,⟨v 1,first⟩,?_⟩
  · simp [Finset.disjoint_left,notF,notG,notJ]
  · rintro t h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact pairs l0 (left.symm ▸ by simp [v]) (left.symm ▸ by simp [v])
    · exact pairs k0.symm pg sg
    · exact pairs rk.symm (right.symm ▸ by simp [v]) (right.symm ▸ by simp [v])
  · rcases width with w|w
    · have s:k.val=2:=by rcases size with rfl|rfl <;> (subst w; rfl)
      have h:=Classification.ThreeEdge.one_inside_count D (by omega) (by omega) W first
      omega
    · have s:k.val=3 ∧ (2:Fin n)∈middle k ∧ (1:Fin n)≠2:=by
        rcases size with rfl|rfl <;> subst w
        · convert three_props_10
        · convert three_props_11
      have h:=Classification.ThreeEdge.two_inside_count D (by omega) (by omega) W first ((orig 2).mpr s.2.1) (inj.ne s.2.2)
      omega

include whole size in
theorem actual_local (hm : M.diagram.m=30) (hb : M.diagram.B=17) (r k : Fin n) (width : k=2 ∨ k=3)
    (i : Fin M.diagram.B) (m : ℕ) (lo : 6≤m) (hi : m≤8) (e : VoronoiAdjacent M.diagram.center
      (vertex M P hkN r 0) (vertex M P hkN r k)) (f j : M.diagram.Face)
    (left : f.val={vertex M P hkN r (-1),vertex M P hkN r 0,O D i})
    (right : j.val={vertex M P hkN r k,vertex M P hkN r (k+1),O D (path D i m)})
    (outside : ∀_ : Classification.ThreeEdge.Cut D i (path D i m),∀z∉steps D i m,face D z∈layer D (Q D) 1) : False:=by
  obtain ⟨W,g,L,L',G,G',R,R',fg,fj,gj,off,rank,inside,_⟩:=
    original_cut M P whole size hkN hm hb r k width i m (by omega) hi e f j left right
  refine Model.ZeroCutLedger.excluded_local D W lo hi hm hb (outside W) f g j L L' G G' R R' fg fj gj off ?_ inside
  intro u hu lay
  have low:=rank u hu
  have one:= (Finset.mem_filter.mp lay).2
  omega

include whole in
theorem actual (hm : M.diagram.m=30) (hb : M.diagram.B=17) (none : ears D=0) (r k : Fin 11) (width : k=2 ∨ k=3)
    (i : Fin M.diagram.B) (m : ℕ) (lo : 6≤m) (hi : m≤9) (e : VoronoiAdjacent M.diagram.center
      (vertex M P hk r 0) (vertex M P hk r k)) (f j : M.diagram.Face)
    (left : f.val={vertex M P hk r (-1),vertex M P hk r 0,O D i})
    (right : j.val={vertex M P hk r k,vertex M P hk r (k+1),O D (path D i m)}) : False:=by
  by_cases short:m≤8
  · have singles:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm.le hb none (M.diagram.rho_lt.trans radius_lt_upperRadius)
    exact actual_local M P whole (Or.inr rfl) hk hm hb r k width i m lo short e f j left right
      (fun _ z _=>singles ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
  · let v:=vertex M P hk r
    have core (t : Fin 11) : v t∈Q D:=(Finset.mem_filter.mp (B18.K10.B18Actual.TenCuts.site_mem M P hk (r+t))).1
    have lhs:VoronoiAdjacent M.diagram.center (O D i) (v 0):=Classification.ShortCaps.original_pair D
      (fun h=>out D i (h.symm ▸ core 0)) (by rw [left]; simp) (by rw [left]; simp [v])
    have rhs:VoronoiAdjacent M.diagram.center (v k) (O D (path D i m)):=Classification.ShortCaps.original_pair D
      (fun h=>out D _ (h ▸ core k)) (by rw [right]; simp [v]) (by rw [right]; simp)
    let chain:Classification.ThreeEdge.Chain D i (path D i m):=⟨v 0,v k,lhs,e,rhs⟩
    have wide:=Classification.ThreeEdge.ten_edges D (b:=17-m) (by omega) (M.diagram.rho_lt.trans radius_lt_upperRadius) chain
    omega

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces
