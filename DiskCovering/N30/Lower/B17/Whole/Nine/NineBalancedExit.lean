module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineModelPrices
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedSource
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedSource

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedExit
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus NineAnnulus.Chart NineAnnulus.Prices DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts
open DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedSource DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open Rings.RingRows (pinNode faceNode centerNode ownerId innerId)
open scoped Classical BigOperators

def decode (v : Fin 13) : Vertex:=if h:v.val<9 then .inl ⟨v.val,h⟩ else .inr ⟨v.val-9,by omega⟩
private theorem left_inverse : ∀v : Vertex,decode (code v)=v:=by decide +kernel

def node (pin : Fin 17→Point) (pts : Fin 30→Point) (tri : Fin 41→Point) (v : Site) : Point:=
  if h:v.val<41 then tri ⟨40-v.val,by omega⟩
  else if h':v.val<71 then pts ⟨70-v.val,by omega⟩ else pin ⟨v.val-71,by omega⟩
private theorem at_pin (a b c) (i : Fin 17) : node a b c (pinNode i)=a i:=by
  simp only [node,pinNode,show ¬71+i.val<41 by omega,show ¬71+i.val<71 by omega,↓reduceDIte,Nat.add_sub_cancel_left]
private theorem at_center (a b c) (i : Fin 30) : node a b c (centerNode i)=b i:=by
  simp only [node,centerNode,show ¬70-i.val<41 by omega,show 70-i.val<71 by omega,↓reduceDIte]
  congr 1;apply Fin.ext;dsimp;omega
private theorem at_face (a b c) (i : Fin 41) : node a b c (faceNode i)=c i:=by
  simp only [node,faceNode,show 40-i.val<41 by omega,↓reduceDIte]
  congr 1;apply Fin.ext;dsimp;omega

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=9) (four : (deepSites M.diagram.center).card=4) (G : Gauge)
local notation "D" => M.diagram

theorem center_face (e : Deep≃Deep) (g : Graph)
    (edges : ∀a b,g.adj a b=true ↔ VoronoiAdjacent M.diagram.center (site M P hk four G e a) (site M P hk four G e b))
    {s : Finset (Fin 13)} (h : s∈sortCode g) :
    ∃F : M.diagram.Face,∀u∈s,site M P hk four G e (decode u)∈F.val:=by
  let v:=site M P hk four G e
  obtain ⟨set,actual,rfl⟩:=sortCode_mem g h
  obtain ⟨count,clique⟩:=Finset.mem_filter.mp actual
  have three:=(Finset.mem_powersetCard.mp count).2
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp three
  have same (i j : Vertex) (hi:i∈({a,b,c}:Finset _)) (hj:j∈({a,b,c}:Finset _)) (ne:i≠j) :
      VoronoiAdjacent M.diagram.center (v i) (v j):=by
    have t:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp clique i hi) j hj
    exact (edges i j).mp (by simpa only [decide_eq_false ne,Bool.false_or] using t)
  have face:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces M.diagram.normalizedCover M.diagram.prepared.private_points
    (same a b (by simp) (by simp) ab) (same b c (by simp) (by simp) bc) (same c a (by simp) (by simp) ac.symm)
  refine ⟨⟨{v a,v b,v c},face⟩,?_⟩
  intro u hu;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hu
  rw [left_inverse]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> simp [v]

include hk four in
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=17) (full : originalBlock M.root=Q D)
    (T : Realized (word balanced) M.diagram.rho)
    (mount : ∀a,T.center a=NineAnnulus.Prices.mirror G.back (M.diagram.center (NineAnnulus.Chart.label M P (G.mark a)))) : False:=by
  obtain ⟨e,listed,adj⟩:=installation M P hk four G hm hb full T mount
  let g:=actual M P hk four G e
  obtain ⟨p,ok⟩:=DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts.lookup DiskCovering.N30.Lower.B17.Whole.Nine.NineModelPrices.all_paid listed
  have checks:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have count:(sortCode g).length=15:=checks.2.2.2.2.2
  let item (i : Fin 15):=(sortCode g).get (i.cast count.symm)
  have real (i : Fin 15):=center_face M P hk four G e g adj (List.get_mem (sortCode g) (i.cast count.symm))
  let F (i : Fin 15):=(real i).choose
  let inner (i : Fin 13):=NineAnnulus.Prices.mirror G.back (M.diagram.center (site M P hk four G e (decode i)))
  let point (i : Fin 30):Point:=if h:i.val<17 then T.center (.inl ⟨i.val,h⟩) else inner ⟨i.val-17,by omega⟩
  let face (i : Fin 41):Point:=if h:i.val<26 then T.witness ⟨i.val,h⟩ else NineAnnulus.Prices.mirror G.back (M.diagram.witness (F ⟨i.val-26,by omega⟩))
  let z:=node T.pin point face
  have outside (i : Fin 17) : point (ownerId i)=T.center (.inl i):=by simp [point,ownerId,i.isLt]
  have deep (i : Fin 13) : point (innerId i)=inner i:=by
    simp only [point,innerId,show ¬17+i.val<17 by omega,↓reduceDIte,Nat.add_sub_cancel_left]
  have shell (i : Rim) : inner (⟨i.val,by omega⟩:Fin 13)=T.center (.inr i):=by
    rw [mount];unfold inner
    apply congrArg (fun k=>NineAnnulus.Prices.mirror G.back (M.diagram.center k))
    simp only [decode, i.isLt, ↓reduceDIte]
    change shellSite M P hk G i=NineAnnulus.Chart.label M P (G.mark (.inr i))
    exact (shell_eq M P hk G i).symm
  have frontPt (a : Mark) : point (DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts.label a)=T.center a:=by
    cases a with
    | inl j=>exact outside j
    | inr i=>exact (deep ⟨i.val,by omega⟩).trans (shell i)
  apply impossible T M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le g p ok z (at_pin _ _ _)
  intro edge he
  rcases (List.mem_append.mp he) with annulus|core
  · rcases List.mem_append.mp annulus with pin|outer
    · obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp pin
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      have oj : owner j.val=.inl j:=congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      have next : owner (j.val+1)=.inl (j+1):=by apply congrArg Sum.inl;apply Fin.ext;rfl
      rcases hj with rfl|rfl
      · simpa only [z,at_pin,at_center,outside,oj] using (T.pins j).1
      · simpa only [z,at_pin,at_center,outside,next] using (T.pins j).2
    · obtain ⟨⟨tri,k⟩,hkf,how⟩:=List.mem_flatMap.mp outer
      obtain ⟨fit,triEq⟩:=List.mem_zipIdx' hkf
      let i : Fin 26:=⟨k,T.count ▸ fit⟩
      have fval (a : Mark) (ha:a∈[tri.1,tri.2.1,tri.2.2]) :
          sqDist (z (faceLeg k (DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts.label a)).1) (z (faceLeg k (DiskCovering.N30.Lower.B17.Whole.Nine.NineModelCosts.label a)).2)≤M.diagram.rho^2:=by
        have below : k<41:=by have h:=i.isLt;change k<26 at h;omega
        simp only [faceLeg,z,at_face,at_center,frontPt,face,Fin.val_natCast,Nat.mod_eq_of_lt below,
          show k < 26 from i.isLt,↓reduceDIte]
        have htri : tri = (NineAnnulus.Chart.faces (word balanced)).get (i.cast T.count.symm) := triEq
        exact T.rods i a (htri ▸ ha)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at how
      rcases how with rfl|rfl|rfl <;> apply fval <;> simp
  · obtain ⟨⟨s,k⟩,hkf,inRod⟩:=List.mem_flatMap.mp core
    obtain ⟨fit,same⟩:=List.mem_zipIdx' hkf
    let i : Fin 15:=⟨k,count ▸ fit⟩
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp inRod
    have vs : v∈item i:=by
      change v∈(sortCode g)[k]
      rw [←same];simpa only [Finset.mem_sort] using hv
    have h:=M.diagram.witness_rods (F i) ((real i).choose_spec v vs)
    have below : 26+k<41:=by have h:=i.isLt;change k<15 at h;omega
    simpa only [z,faceLeg,at_face,at_center,face,deep,inner,Fin.val_natCast,Nat.mod_eq_of_lt below,
      show ¬26+k<26 by omega,↓reduceDIte,Nat.add_sub_cancel_left,mirror_dist] using h

end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedExit
