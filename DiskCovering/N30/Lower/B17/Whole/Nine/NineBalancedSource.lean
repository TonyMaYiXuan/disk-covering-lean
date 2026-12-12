module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedSource
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus NineAnnulus.Chart NineAnnulus.Prices DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords
open DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Fin.NatCast

/-- A four-point reindexing sorts the incident masks. Distinct physical deep
vertices stay distinct when two mask scores agree. -/
private theorem sort_four (f : Deep→ℕ) : ∃e : Deep ≃ Deep,Monotone (f ∘ e):=by
  let key (d : Deep):=4*f d+d.val
  have inj : Function.Injective key:=by
    intro a b h
    have ha:=a.isLt;have hb:=b.isLt
    apply Fin.ext;dsimp [key] at h;omega
  let K:=Finset.univ.image key
  have four : K.card=4:=by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  let index:=K.orderEmbOfFin four
  let atIndex (i : Deep) : Deep:=⟨index i%4,Nat.mod_lt _ (by decide)⟩
  have eq (i : Deep) : key (atIndex i)=index i:=by
    have mem: index i∈K:=Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨d,_,hd⟩:=Finset.mem_image.mp mem
    have new : atIndex i=d:=by
      apply Fin.ext
      change index i%4=d.val
      rw [←hd];dsimp [key];omega
    rwa [new]
  have on : Function.Injective atIndex:=by
    intro i j h;apply index.injective;rw [←eq i,←eq j,h]
  let e := Equiv.ofBijective atIndex ((Finite.injective_iff_bijective).mp on)
  refine ⟨e,fun {a b} ab=>?_⟩
  have le:=index.monotone ab
  rw [←eq a,←eq b] at le
  change 4*f (atIndex a)+(atIndex a).val≤4*f (atIndex b)+(atIndex b).val at le
  change f (atIndex a)≤f (atIndex b)
  have ha:=(atIndex a).isLt;have hb:=(atIndex b).isLt;omega

def encode (q : Deep→Deep→Bool) : Fin 64:=
  ((if q 0 1 then 1 else 0)+(if q 0 2 then 2 else 0)+(if q 0 3 then 4 else 0)+
  (if q 1 2 then 8 else 0)+(if q 1 3 then 16 else 0)+(if q 2 3 then 32 else 0):ℕ)
private theorem bit : ∀a b c d e f : Bool,
    ∀i j : Deep, dd (encode (fun i j=>[a,b,c,d,e,f].getD (pairIndex i j) false)) i j=
      (decide (i≠j) && [a,b,c,d,e,f].getD (pairIndex i j) false):=by native_decide

theorem encode_eq (q : Deep→Deep→Bool) (sym : ∀i j,q i j=q j i) (no : ∀i,q i i=false) :
    ∀i j,dd (encode q) i j=q i j:=by
  intro i j
  have h:=bit (q 0 1) (q 0 2) (q 0 3) (q 1 2) (q 1 3) (q 2 3) i j
  change dd (encode q) i j=_ at h
  rw [h]
  fin_cases i <;> fin_cases j <;> first | exact (no _).symm | rfl | apply sym

private theorem pure_edges : ∀i : Rim,(∑ j : Rim, if ring i j && ring (i+1) j then (1:ℕ) else 0)=0:=by decide +kernel

theorem partition (g : Graph) (ls : g.masks=List.ofFn g.mask) (valid : Valid g)
    (safeMasks : ∀d,safe (g.mask d)) : g.masks∈available 4 ∅:=by
  have common (i : Rim) : (Finset.univ.filter fun d : Deep=>i∈edges (g.mask d)).card=1:=by
    have seen:=valid.2.2 (.inl i) (.inl (i+1)) (by simp [NineBalancedModels.Graph.adj,DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry.ring])
    have now : boundary (.inl i) (.inl (i+1))=true:=by simp [boundary,DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry.ring]
    rw [ite_eq_left now,NineBalancedModels.Graph.common,Finset.card_filter,Fintype.sum_sum_type] at seen
    have left0 : (∑ j : Rim, if (g.adj (.inl i) (.inl j) && g.adj (.inl (i+1)) (.inl j))=true then 1 else 0)=0:=by
      refine (Finset.sum_congr rfl fun j _=>?_).trans (pure_edges i)
      dsimp only [NineBalancedModels.Graph.adj,boundary]; rfl
    rw [left0,zero_add] at seen
    rw [Finset.card_filter]
    simpa only [NineBalancedModels.Graph.adj,Bool.and_eq_true_iff,decide_eq_true_eq,edges,Finset.mem_filter] using seen
  have cover (m : List Mask) (i : Rim) : i∈DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels.covers m ↔ ∃s∈m,i∈edges s:=by
    induction m with
    | nil=>simp [DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels.covers]
    | cons a m ih=>
      change i∈edges a ∪DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels.covers m ↔ _
      simp [ih,or_and_right,exists_or]
  have all : DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels.covers g.masks=Finset.univ:=by
    apply Finset.eq_univ_of_forall
    intro i
    have non : 0<(Finset.univ.filter fun d : Deep=>i∈edges (g.mask d)).card:=by rw [common];decide
    obtain ⟨d,hd⟩:=Finset.card_pos.mp non
    apply (cover _ _).mpr
    refine ⟨g.mask d,?_,(Finset.mem_filter.mp hd).2⟩
    rw [ls];exact List.mem_ofFn.mpr ⟨d,rfl⟩
  have num : edges_count g.masks=9:=by
    rw [edges_count,ls,List.map_ofFn,List.sum_ofFn]
    dsimp only [Function.comp_apply]
    have each (d : Deep) : (edges (g.mask d)).card=∑i : Rim, if i∈edges (g.mask d) then (1:ℕ) else 0:=by
      rw [Finset.sum_boole,Nat.cast_id,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp_rw [each]
    rw [Finset.sum_comm]
    have rev (i : Rim) : (∑d : Deep,if i∈edges (g.mask d) then (1:ℕ) else 0)=1:=by
      simpa only [Finset.card_filter] using common i
    simp [rev]
  have length : g.masks.length=4:=by rw [ls,List.length_ofFn]
  rw [←length]
  apply listed _ _ _ (by simpa only [Finset.empty_union] using all) (by simpa using num)
  intro m hm
  rw [ls] at hm
  obtain ⟨d,rfl⟩:=List.mem_ofFn.mp hm
  exact safeMasks d

private theorem rim_rotates : ∀g : Rim,∀b : Bool,
  (Finset.univ.image (fun i : Rim=>({shift g b i,shift g b (i+1)}:Finset Rim)))=
  Finset.univ.image (fun i : Rim=>({i,i+1}:Finset Rim)):=by decide +kernel
private theorem test_pair : ∀a b : Vertex,({a,b}:Finset _)∈boundaryPairs ↔ boundary a b=true:=by decide +kernel

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=9) (four : (deepSites M.diagram.center).card=4) (G : Gauge)
local notation "D" => M.diagram

def rename (e : Deep≃Deep) : Vertex≃Vertex:=Equiv.sumCongr (Equiv.refl Rim) e
def site (e : Deep≃Deep) := name M P hk four G ∘ rename e

theorem rim_pairs (full : originalBlock M.root=Q D) (e : Deep≃Deep) (a b : Vertex) :
    {site M P hk four G e a,site M P hk four G e b}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (Q D) ↔
      boundary a b=true:=by
  let n:=site M P hk four G e
  let v (i : Rim):=P.vertex (i.cast hk.symm)
  have step (i : Rim):(i+1).cast hk.symm=finRotate P.size (i.cast hk.symm):=by
    apply Fin.ext;simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_add,Fin.val_one,Fin.val_cast,hk]
  have raw : DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (Q D)=
      (Finset.univ.image (fun i : Rim=>({i,i+1}:Finset Rim))).image (Finset.image v):=by
    rw [←full,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs,P.rim_complete,Finset.image_image,Finset.image_image]
    ext z
    simp only [Function.comp_apply,Finset.mem_image,Finset.mem_univ,true_and,Finset.image_insert,Finset.image_singleton]
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨i.cast hk,by simp only [v,step,Fin.cast_cast,Fin.cast_eq_self]⟩
    · rintro ⟨i,rfl⟩;exact ⟨i.cast hk.symm,by rw [←step]⟩
  have re : DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (Q D)=boundaryPairs.image (Finset.image n):=by
    rw [raw,←rim_rotates G.rim G.back,boundaryPairs,Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply,Finset.image_insert,Finset.image_singleton];rfl
  rw [re,←test_pair]
  constructor
  · intro h;obtain ⟨s,hs,he⟩:=Finset.mem_image.mp h
    have z:s=({a,b}:Finset _):=Finset.image_injective ((distinct M P hk four G).comp (rename e).injective)
      (he.trans (by simp only [Finset.image_insert,Finset.image_singleton]; rfl))
    exact z ▸ hs
  · intro h
    exact Finset.mem_image.mpr ⟨{a,b},h,by simp [n]⟩

theorem count_sites (hm : M.diagram.m=30) (hb : M.diagram.B=17) (e : Deep≃Deep)
    (f : Fin M.diagram.m→Prop) [DecidablePred f] :
    ((Q D).filter f).card=(Finset.univ.filter fun v=>f (site M P hk four G e v)).card:=by
  rw [counts M P hk four G hm hb f,Finset.card_filter,Finset.card_filter]
  exact ((rename e).sum_comp fun v=>if f (name M P hk four G v) then 1 else 0).symm

def actualMask (d : Deep) : Mask := by
  classical
  exact Finset.univ.filter fun i=>VoronoiAdjacent M.diagram.center (deepSite M four d) (shellSite M P hk G i)
def actual (e : Deep≃Deep) : Graph := by
  classical
  exact ⟨List.ofFn (fun d=>actualMask M P hk four G (e d)),
    encode fun i j=>decide (VoronoiAdjacent M.diagram.center (deepSite M four (e i)) (deepSite M four (e j)))⟩

theorem mask_eq (e : Deep≃Deep) (d : Deep) :
    (actual M P hk four G e).mask d=actualMask M P hk four G (e d):=by
  simp [NineBalancedModels.Graph.mask,actual]; fin_cases d <;> rfl

theorem installation (hm : M.diagram.m=30) (hb : M.diagram.B=17) (full : originalBlock M.root=Q D)
    (T : Realized (word balanced) M.diagram.rho)
    (mount : ∀a,T.center a=NineAnnulus.Prices.mirror G.back (M.diagram.center (NineAnnulus.Chart.label M P (G.mark a)))) :
    ∃e : Deep≃Deep,let g:=actual M P hk four G e
      g∈domains ∧ ∀a b,g.adj a b=true ↔ VoronoiAdjacent M.diagram.center
        (site M P hk four G e a) (site M P hk four G e b):=by
  classical
  obtain ⟨e,sorted⟩:=sort_four (fun d=>score (actualMask M P hk four G d))
  let g:=actual M P hk four G e
  let n:=site M P hk four G e
  let adj:=VoronoiAdjacent M.diagram.center
  have mask:=mask_eq M P hk four G e
  have eqm : g.masks=List.ofFn g.mask:=congrArg List.ofFn (funext (fun d=>(mask d).symm))
  obtain ⟨ss,separated⟩:=physical_restrictions M P hk G T mount
  have safes (d : Deep) : safe (g.mask d):=by
    rw [mask d]
    intro i h before
    exact separated _ i (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp before).2
  have eq (a b : Vertex) : g.adj a b=true ↔ adj (n a) (n b):=by
    cases a with
    | inl i=>
      cases b with
      | inl j=>
        constructor
        · intro h
          have edge:=(rim_pairs M P hk four G full e (.inl i) (.inl j)).mpr h
          exact (pair_mem_voronoiEdges_iff _ _ _).mp
            (Finset.mem_filter.mp (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs_subset M.diagram.normalizedCover _ edge)).1
        · exact ss i j
      | inr d=>
        simp only [NineBalancedModels.Graph.adj,decide_eq_true_eq,g,mask,actualMask,Finset.mem_filter,Finset.mem_univ,true_and,n,site,rename,name,adj]
        exact ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩
    | inr d=>
      cases b with
      | inl i=>simp only [NineBalancedModels.Graph.adj,decide_eq_true_eq,g,mask,actualMask,Finset.mem_filter,Finset.mem_univ,true_and,n,site,rename,name,adj];rfl
      | inr k=>
        let q (a b : Deep):=decide (adj (deepSite M four (e a)) (deepSite M four (e b)))
        have sym (a b : Deep) : q a b=q b a:=Bool.eq_iff_iff.mpr (by
          simp only [q,decide_eq_true_eq];exact ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩)
        have irr (a : Deep) : q a a=false:=decide_eq_false (fun h=>h.1 rfl)
        change dd (encode q) d k=true ↔ _
        rw [encode_eq q sym irr];simp only [q,n,site,rename,name,adj,decide_eq_true_eq];rfl
  have deg (d : Deep) : g.degree d=(neighbors M.diagram.center (n (.inr d))).card:=by
    have count:=count_sites M P hk four G hm hb e (adj (n (.inr d)))
    have mem:=low_mem M four (e d)
    have ns:(Q D).filter (adj (n (.inr d)))=neighbors M.diagram.center (n (.inr d)):=by
      ext b;simp only [Finset.mem_filter,mem_neighbors]
      exact ⟨And.right,fun h=>⟨deep_neighbor_interior (Finset.mem_sdiff.mp mem).1 (Finset.mem_sdiff.mp mem).2 h,h⟩⟩
    rw [ns] at count
    simpa only [NineBalancedModels.Graph.degree,eq] using count.symm
  have structureOk : Valid g:=by
    refine ⟨fun d=>?_,fun d k edge both=>?_,fun a b edge=>?_⟩
    · rw [deg];exact interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
        (mem_interiorSites.mp (Finset.mem_sdiff.mp (low_mem M four (e d))).1)
    · have bad:=Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (low_mem M four (e d))).1
        (Finset.mem_sdiff.mp (low_mem M four (e k))).1 ((deg d).symm.trans both.1) ((deg k).symm.trans both.2)
      exact bad ((eq (.inr d) (.inr k)).mp edge)
    · have third:=B15.HighCore.third_count M full (owned M P hk four G (rename e a))
        (owned M P hk four G (rename e b)) ((eq a b).mp edge)
      change ((Q D).filter (@B15.HighCore.third _ _ M.diagram (n a) (n b))).card=
        if {n a,n b}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (Q D) then 1 else 2 at third
      rw [count_sites M P hk four G hm hb e] at third
      simp only [n,rim_pairs M P hk four G full e] at third
      rw [NineBalancedModels.Graph.common,←third]; congr 1; ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [Bool.and_eq_true_iff,eq,B15.HighCore.third,n,adj]
  have ordered : (g.masks.map DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels.score).Pairwise (·≤·):=by
    rw [eqm,List.map_ofFn]
    apply List.pairwise_iff_get.mpr
    intro i j le
    simp only [List.get_ofFn,Function.comp_apply,g,mask]
    exact sorted (Fin.le_iff_val_le_val.mpr le.le)
  exact ⟨e,listed_domain g (partition g eqm structureOk safes) ordered structureOk,eq⟩

end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedSource
