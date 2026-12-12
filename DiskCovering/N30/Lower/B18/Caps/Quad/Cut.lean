module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Ledger
public import DiskCovering.N30.Lower.B18.K10.Bare.Grammar
public import DiskCovering.N30.Lower.B18.K10.Collar

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut
open Root (radius_lt_upperRadius)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.ShortSeparator
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling B15.PositiveCells.ShellFan Fin.NatCast
open scoped Classical
private theorem quad_cut_checks :
    (K10.B18Actual.TenCuts.ProperChord (3 : Fin 10) ∧ ¬((3 : Fin 10) = -2 ∨ (3 : Fin 10) = -3) ∧
      (1 : Fin 10) ∈ K10.B18Actual.TenCuts.middle (3 : Fin 10) ∧ (2 : Fin 10) ∈ K10.B18Actual.TenCuts.middle (3 : Fin 10) ∧
      (1 : Fin 10) ≠ 2) ∧
    (K10.B18Actual.TenCuts.ProperChord (3 : Fin 11) ∧ ¬((3 : Fin 11) = -2 ∨ (3 : Fin 11) = -3) ∧
      (1 : Fin 11) ∈ K10.B18Actual.TenCuts.middle (3 : Fin 11) ∧ (2 : Fin 11) ∈ K10.B18Actual.TenCuts.middle (3 : Fin 11) ∧
      (1 : Fin 11) ≠ 2) := by
  decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {n : Nat} [NeZero n] (hk : P.size=n)
local notation "D" => M.diagram
variable (whole : originalBlock M.root=Q M.diagram)
local notation "v" => K10.B18Actual.TenCuts.site M P hk

def start (p : Fin n) := K10.B18Actual.TenCollar.ownerAt M P (Planar.B18Actual.RunGeometry.walked M P whole (p.val+1))
def span (p : Fin n) := Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (p.val+1))+
  Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (p.val+2))

private theorem at_nat (k : Nat) : v (↑k:Fin n)=P.vertex (shellAt M P k) := by
  apply congrArg P.vertex
  apply Fin.ext
  simp [shellAt,hk]

omit [NeZero n] in
private theorem end_at (p : Fin n) :
    path D (start M P whole p) (span M P whole p)=K10.B18Actual.TenCollar.ownerAt M P (Planar.B18Actual.RunGeometry.walked M P whole (p.val+3)) := by
  rw [start,K10.B18Actual.TenCollar.ownerAt,path_add]
  apply congrArg _
  change Planar.B18Actual.RunGeometry.walked M P whole (p.val+1)+_ = Planar.B18Actual.RunGeometry.walked M P whole (p.val+1+1+1)
  simp only [span,Planar.B18Actual.RunGeometry.walked,Finset.sum_range_succ]
  omega

/-- An actual DSS on a shell chord of cyclic length three determines the original
boundary cut, independent of the number of deep sites. -/
theorem original_of_root (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (mix : Classification.ShortCaps.MixedSpan D) (p : Fin n) (f : ↥(K10.B18Actual.TenDss.dss M))
    (fs : v p∈f.val.val) (ft : v (p+3)∈f.val.val)
    (st : VoronoiAdjacent M.diagram.center (v p) (v (p+3))) :
    let a:=start M P whole p
    let k:=span M P whole p
    ∃ (C : Classification.ThreeEdge.Cut D a (path D a k)) (root : ↥(K10.B18Actual.TenDss.dss M)),
      C.p=v p ∧ C.s=v (p+3) ∧ C.p∈root.val.val ∧ C.s∈root.val.val ∧
      1≤k ∧ k≤8 := by
  let a:=start M P whole p
  let k:=span M P whole p
  let b:=path D a k
  let s:=v p
  let t:=v (p+3)
  have base (i : Fin n) : v i∈Q D:=(Finset.mem_filter.mp (K10.B18Actual.TenCuts.site_mem M P hk i)).1
  have ip : s∈Q D:=base p
  have it : t∈Q D:=base (p+3)
  have s0 : s=P.vertex (shellAt M P p.val):=by simpa [s] using at_nat M P hk p.val
  have t3 : t=P.vertex (shellAt M P (p.val+3)):=by
    simpa [t,Nat.cast_add] using at_nat M P hk (p.val+3)
  have side1:=K10.B18Actual.TenCollar.rim_face M P whole mix p.val
  have side2:=K10.B18Actual.TenCollar.rim_face M P whole mix (p.val+2)
  change _={P.vertex (shellAt M P p.val),P.vertex (shellAt M P (p.val+1)),O D a} at side1
  change _={P.vertex (shellAt M P (p.val+2)),P.vertex (shellAt M P (p.val+3)),
    O D (K10.B18Actual.TenCollar.ownerAt M P (Planar.B18Actual.RunGeometry.walked M P whole (p.val+3)))} at side2
  rw [←s0] at side1
  rw [←t3,←end_at M P whole p] at side2
  have l : VoronoiAdjacent M.diagram.center (O D a) s:=Classification.ShortCaps.original_pair D
    (fun eq=>out D a (eq.symm ▸ ip)) (by rw [side1]; simp) (by rw [side1]; simp)
  have r : VoronoiAdjacent M.diagram.center t (O D b):=Classification.ShortCaps.original_pair D
    (fun eq=>out D b (eq ▸ it)) (by rw [side2]; simp) (by rw [side2]; dsimp only [b,a,k]; simp)
  have le4 (j : Nat) : Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P j)≤4:=
    (Planar.B18Actual.RunGeometry.prefix_cap_of_span M P whole (by rcases hb with b|b <;> omega) hm.le mix
      (shellAt M P j) _ le_rfl).1
  have h8 : k≤8:=by
    change _+_≤8
    have one:=le4 (p.val+1)
    have two:=le4 (p.val+2)
    omega
  refine ⟨⟨⟨s,t,l,st,r⟩,ip,it⟩,f,rfl,rfl,fs,ft,?_,h8⟩
  by_contra! zero
  have k0 : k=0:=by omega
  have same : b=a:=by dsimp only [b];rw [k0];rfl
  rw [same] at r
  obtain ⟨F,tri⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points l st r
  let E:=edgeOfAdjacent st
  have sub : E.val⊆Q D:=Finset.insert_subset_iff.mpr ⟨ip,Finset.singleton_subset_iff.mpr it⟩
  have touch : E.val⊆F.val:=by rw [tri];change ({s,t}:Finset _)⊆{O D a,s,t};exact Finset.subset_insert _ _
  have outside : ¬F.val⊆Q D:=fun h=>out D a (h (tri.symm ▸ Finset.mem_insert_self _ _))
  obtain ⟨i,atRim⟩:=Classification.ThreeEdge.exposed M P whole E sub F touch outside
  have proper : K10.B18Actual.TenCuts.ProperChord (3:Fin n):=by
    rcases size with rfl|rfl
    · convert quad_cut_checks.1.1
    · convert quad_cut_checks.2.1
  have adjusted : VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.vertex M P hk p 0) (K10.B18Actual.TenCuts.vertex M P hk p 3):=by
    simpa [K10.B18Actual.TenCuts.vertex,s,t] using st
  have notRim:=K10.B18Actual.TenCuts.chord_not_rim M P hk p size 3 proper adjusted i
  apply notRim
  simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent,K10.B18Actual.TenCuts.vertex,add_zero,E,s,t] using atRim

/-- From an original three-step gap take its physical two end spokes, middle
shell chord, true DSS root and exact positive owner span. -/
theorem original (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (mix : Classification.ShortCaps.MixedSpan D) {x y : Fin M.diagram.m} (pair : deepSites M.diagram.center={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) (p : Fin n)
    (gap : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)) :
    let a:=start M P whole p
    let k:=span M P whole p
    ∃ (C : Classification.ThreeEdge.Cut D a (path D a k)) (root : ↥(K10.B18Actual.TenDss.dss M)),
      C.p=v p ∧ C.s=v (p+3) ∧ C.p∈root.val.val ∧ C.s∈root.val.val ∧
      1≤k ∧ k≤8 := by
  let s:=v p
  let t:=v (p+3)
  have active:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.three_pair size _ gap
  obtain ⟨f,row,_⟩:=Planar.B18Actual.ActiveCycle.unique_source M P hk size hm hb mix whole pair edge active
  have fs : s∈f.val.val := (Finset.mem_sdiff.mp
      (row.symm ▸ Finset.mem_image_of_mem v (Finset.mem_insert_self p {p+3}))).1
  have ft : t∈f.val.val := (Finset.mem_sdiff.mp
      (row.symm ▸ Finset.mem_image_of_mem v (Finset.mem_insert_of_mem (Finset.mem_singleton_self (p+3))))).1
  have st : VoronoiAdjacent M.diagram.center s t:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.bare_bond M P hk size hm hb mix whole pair edge active
  exact original_of_root M P hk whole size hm hb mix p f fs ft st

/-- The two skipped sites of an original three-step chord occupy its positive
cap. Their complete original stars lie inside. The deep-rooted face cannot be
among the charged cap faces. -/
structure RealCap (p : Fin n) where
  cut : Classification.ThreeEdge.Cut D (start M P whole p) (path D (start M P whole p) (span M P whole p))
  root : M.diagram.Face
  p_eq : cut.p=v p
  s_eq : cut.s=v (p+3)
  low : 1≤span M P whole p
  high : span M P whole p≤8
  privateSites : Classification.ThreeEdge.insideSites D cut={v (p+1),v (p+2)}
  rootInner : root.val⊆Q D
  rootBase : root.val\deepSites M.diagram.center={v p,v (p+3)}
  outerRoot : root∉Classification.ThreeEdge.capFaces D cut
  many : span M P whole p+5≤(Classification.ThreeEdge.capFaces D cut).card
  paid : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.Paid D (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.capLot D cut root)
  deepRoot : ∃ z∈deepSites M.diagram.center,z∈root.val

theorem real_cap_of_root (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (mix : Classification.ShortCaps.MixedSpan D) (p : Fin n) (f0 : ↥(K10.B18Actual.TenDss.dss M))
    (fs : v p∈f0.val.val) (ft : v (p+3)∈f0.val.val)
    (st : VoronoiAdjacent M.diagram.center (v p) (v (p+3))) :
    Nonempty (RealCap M P hk whole p) := by
  obtain ⟨C,f,pc,sc,pf,sf,low,high⟩:=original_of_root M P hk whole size hm hb mix p f0 fs ft st
  let k:=span M P whole p
  have hB : k<M.diagram.B:=by rcases hb with h|h <;> omega
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have long:=Classification.ThreeEdge.ten_edges D (b:=M.diagram.B-k) (by omega) hU C.toChain
  have small:=(B17.Cuts.CutPrices.full M hm.le hb mix) C low (by omega)
  have sx:C.p∈shellSites M.diagram.center:=pc.symm ▸ K10.B18Actual.TenCuts.site_mem M P hk p
  have sy:C.s∈shellSites M.diagram.center:=sc.symm ▸ K10.B18Actual.TenCuts.site_mem M P hk (p+3)
  let W : B17.Cuts.CutGeometry.ShellSide D:=⟨_,_,C,sx,sy,small,Classification.ThreeEdge.deep_free D C small⟩
  have Mv : VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.vertex M P hk p 0) (K10.B18Actual.TenCuts.vertex M P hk p 3):=by
    simpa [K10.B18Actual.TenCuts.vertex,pc,sc] using C.middle
  have base : W.base=edgeOfAdjacent Mv:=by
    apply Subtype.ext
    change ({C.s,C.p}:Finset _)=_
    simp [edgeOfAdjacent,K10.B18Actual.TenCuts.vertex,pc,sc,Finset.pair_comm]
  have proper : K10.B18Actual.TenCuts.ProperChord (3:Fin n):=by
    rcases size with rfl|rfl
    · convert quad_cut_checks.1.1
    · convert quad_cut_checks.2.1
  have ⟨right,one,two,unequal⟩ : ¬((3:Fin n)= -2 ∨ (3:Fin n)= -3) ∧
      (1:Fin n)∈K10.B18Actual.TenCuts.middle (3:Fin n) ∧
      (2:Fin n)∈K10.B18Actual.TenCuts.middle (3:Fin n) ∧
      (1:Fin n)≠2 := by
    rcases size with rfl|rfl
    · convert quad_cut_checks.1.2
    · convert quad_cut_checks.2.2
  have side:=K10.B18Actual.TenCuts.sector_of M P hk p size whole 3 proper Mv W base
  have internal (j : Fin n) (mem : j∈K10.B18Actual.TenCuts.middle (3:Fin n)) : v (p+j)∈Classification.ThreeEdge.insideSites D C := by
    have eq:=(side.resolve_right (fun h=>right h.1)).2
    have hj := mem
    rw [← eq] at hj
    simpa [K10.B18Actual.TenCuts.vertex,W] using (Finset.mem_filter.mp hj).2
  have h1:=internal 1 one
  have h2:=internal 2 two
  have diff : v (p+1)≠v (p+2):=by
    intro eq
    have e : p+1=p+2:=Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val (P.vertex.injective eq))
    have bad : (1:Fin n)=2:=add_left_cancel e
    exact unequal bad
  have both : Classification.ThreeEdge.insideSites D C={v (p+1),v (p+2)}:=by
    apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩) _).symm
    simpa [Finset.card_pair diff] using small
  obtain ⟨z,deep,slots⟩:=K10.B18Actual.TenDss.source M f
  have zf : z∈f.val.val:=slots.symm ▸ Finset.mem_insert_self _ _
  have outside : f.val∉Classification.ThreeEdge.capFaces D C:=fun h=>W.excludes h zf deep
  have count:=Classification.ThreeEdge.two_inside_count D low hB C h1 h2 diff
  have baseEq : K10.B18Actual.TenDss.base M f={v p,v (p+3)}:=by
    have member (j : Fin n) (jf : v j∈f.val.val) : v j∈K10.B18Actual.TenDss.base M f :=
      Finset.mem_sdiff.mpr ⟨jf,fun h=>(Finset.mem_sdiff.mp h).2 (K10.B18Actual.TenCuts.site_mem M P hk j)⟩
    have neq : v p≠v (p+3):=pc ▸ sc ▸ C.middle.1
    apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨member p (pc ▸ pf),Finset.singleton_subset_iff.mpr (member _ (sc ▸ sf))⟩) _).symm
    rw [K10.B18Actual.TenDss.base_card,Finset.card_pair neq]
  exact ⟨⟨C,f.val,pc,sc,low,high,both,(Classification.B17Profile.SeventeenProfile.core_iff D _).mp (Finset.mem_filter.mp f.property).1,baseEq,outside,count,
    DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger.cap_paid D C f.val pf sf outside hU low high hB,⟨z,deep,zf⟩⟩⟩

theorem real_cap (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (mix : Classification.ShortCaps.MixedSpan D) {x y : Fin M.diagram.m} (pair : deepSites M.diagram.center={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) (p : Fin n)
    (gap : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)) :
    Nonempty (RealCap M P hk whole p) := by
  let s:=v p
  let t:=v (p+3)
  have active:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.three_pair size _ gap
  obtain ⟨f,row,_⟩:=Planar.B18Actual.ActiveCycle.unique_source M P hk size hm hb mix whole pair edge active
  have fs : s∈f.val.val := (Finset.mem_sdiff.mp
      (row.symm ▸ Finset.mem_image_of_mem v (Finset.mem_insert_self p {p+3}))).1
  have ft : t∈f.val.val := (Finset.mem_sdiff.mp
      (row.symm ▸ Finset.mem_image_of_mem v (Finset.mem_insert_of_mem (Finset.mem_singleton_self (p+3))))).1
  have st : VoronoiAdjacent M.diagram.center s t:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.bare_bond M P hk size hm hb mix whole pair edge active
  exact real_cap_of_root M P hk whole size hm hb mix p f fs ft st

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut
