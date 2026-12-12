module

public import DiskCovering.N29.Lower.B16.K11.CatalogPoses

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
open Geometry.Basic (length)
open scoped BigOperators

def pool : List Face := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.filter (fun f=>decide (f∈admissible))
def two : List Face := ((List.finRange 13).flatMap (fun i=>(List.finRange 13).filterMap (fun j=>
  if j>i then some ({i,j}:Face) else none))).filter (fun e=>decide (e∈possibleEdges))
def available (s : Complex) (t : Face) := decide (t∉s ∧ ∀ e∈t.powersetCard 2,atEdge s e<quota e)
def choices (s : Complex) := pool.filter (available s)
def join (set : Complex) (t : Face) := decide (t∉set ∧ t.powersetCard 2⊆DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton set)
def forced (set : Complex) := pool.filter (join set)
def shortfalls (s : Complex) := two.filter (fun e=>decide
  ((e∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.boundary ∨ e∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) ∧ atEdge s e<quota e))
def minimumBranch (all : List Face) (rows : List (List Face)) :=
  rows.foldl (fun best row=>if row.length<best.length then row else best) all
def branches (s : Complex) : List Face :=
  let opt:=choices s
  match (forced s).head? with
  | some t => if t∈opt then [t] else []
  | none => minimumBranch opt ((shortfalls s).map (fun e=>opt.filter (fun t=>decide (e⊆t))))
def countFits (s : Complex) := decide ((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s).card≤25 ∧ s.card+(forced s).toFinset.card≤13)

def fits (s : Complex) := countFits s && noShortCycle (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s)
theorem edgeTrace_mono {a b : Complex} (sub : a⊆b) (i : Fin 11) (steps : List ℕ)
    (hit : edgeTrace a i steps=true) : edgeTrace b i steps=true:=by
  induction steps generalizing i with
  | nil=>rfl
  | cons k ks ih=>
    obtain ⟨one,rest⟩:=Bool.and_eq_true_iff.mp hit
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sub (of_decide_eq_true one)),ih _ rest⟩

theorem pool_mem (t : Face) : t∈pool↔t∈admissible := by
  change t∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.filter _↔_
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨List.mem_toFinset.mp (Finset.mem_filter.mp h).1,h⟩⟩
theorem skel_mono {s g : Complex} (sub : s⊆g) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s⊆DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton g := by
  intro e m;obtain ⟨f,h,inc⟩:=Finset.mem_biUnion.mp m;exact Finset.mem_biUnion.mpr ⟨f,sub h,inc⟩
theorem row_mono {s g : Complex} (sub : s⊆g) (e : Face) : atEdge s e≤atEdge g e :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

theorem force_true {g s : Complex} (good : required g) (sub : s⊆g) {t : Face} (m : t∈forced s) : t∈g \ s := by
  obtain ⟨opt,ok⟩:=List.mem_filter.mp m
  obtain ⟨fresh,es⟩:=of_decide_eq_true ok
  have nh:=(Finset.mem_filter.mp (pool_mem t |>.mp opt)).1
  rw [all_triples] at nh
  obtain ⟨a,b,c,ab,ac,bc,eq⟩:=Finset.card_eq_three.mp (Finset.mem_powersetCard.mp nh).2
  have get {u v : Site} (su : u∈t) (sv : v∈t) (ne : u≠v) : ({u,v}:Face)∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton g :=
    skel_mono sub (es (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨su,Finset.singleton_subset_iff.mpr sv⟩,by simp [ne]⟩))
  have A : a∈t := by rw [eq];simp
  have B : b∈t := by rw [eq];simp
  have C : c∈t := by rw [eq];simp
  exact Finset.mem_sdiff.mpr ⟨by rw [eq];exact good.2.2.2.2.2.1 a b c (get A B ab) (get B C bc) (get C A ac.symm),fresh⟩

theorem always_fits {g s : Complex} (good : required g) (sub : s⊆g) : fits s=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  swap
  · apply List.all_eq_true.mpr;intro i _
    apply List.all_eq_true.mpr;intro ks m
    have p:=List.all_eq_true.mp (List.all_eq_true.mp good.2.2.2.2.2.2.2 i (by simp)) ks m
    cases h:edgeTrace (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.skeleton s) i ks with
    | false=>rfl
    | true=>
      have bad:=edgeTrace_mono (skel_mono sub) _ _ h
      simp [bad] at p
  apply decide_eq_true
  have e := (Finset.card_le_card (skel_mono sub)).trans_eq good.2.2.1
  have f : (forced s).toFinset.card≤(g \ s).card := Finset.card_le_card (fun _ h=>force_true good sub (List.mem_toFinset.mp h))
  have decomp:=Finset.card_sdiff_add_card_eq_card sub
  have n:=good.1
  exact ⟨e,by omega⟩

theorem may_extend {g s : Complex} (good : required g) (sub : s⊆g) {f : Face} (m : f∈g \ s) : f∈choices s := by
  obtain ⟨fg,fresh⟩:=Finset.mem_sdiff.mp m
  apply List.mem_filter.mpr
  refine ⟨(pool_mem f).mpr (good.2.1 fg),decide_eq_true ⟨fresh,?_⟩⟩
  intro e inF
  have sub' : insert f s⊆g := Finset.insert_subset_iff.mpr ⟨fg,sub⟩
  have count:=row_mono sub' e
  rw [good.2.2.2.2.1 e (Finset.mem_biUnion.mpr ⟨f,fg,inF⟩)] at count
  have yes:=(Finset.mem_powersetCard.mp inF).1
  simp only [atEdge,Finset.filter_insert,ite_eq_left yes,Finset.card_insert_of_notMem (fun h=>fresh (Finset.mem_filter.mp h).1)] at count
  change (s.filter (fun t=>e⊆t)).card+1≤quota e at count
  exact count

private theorem min_safe {a : List Face} {bs : List (List Face)} {P : Face→Prop}
    (first : ∃ t∈a,P t) (rows : ∀ b∈bs,∃ t∈b,P t) : ∃ t∈minimumBranch a bs,P t := by
  induction bs generalizing a with
  | nil => exact first
  | cons b bs ih =>
    apply ih
    · change ∃ t ∈ (if b.length<a.length then b else a),P t
      split
      · exact rows b (List.mem_cons_self ..)
      · exact first
    · exact fun r m=>rows r (by simp [m])

attribute [local irreducible] forced choices

theorem has_branch {g s : Complex} (good : required g) (sub : s⊆g) (small : s.card<g.card) :
    ∃ t∈branches s,t∈g \ s := by
  have next : ∃ t∈choices s,t∈g \ s := by
    have k:=Finset.card_sdiff_add_card_eq_card sub
    obtain ⟨t,m⟩:=Finset.card_pos.mp (show 0<(g \ s).card by omega)
    exact ⟨t,may_extend good sub m,m⟩
  cases found : (forced s).head? with
  | some t =>
    have first : t∈forced s := List.mem_of_head? found
    have h:=force_true good sub first
    refine ⟨t,?_,h⟩
    unfold branches
    dsimp only
    rw [found]
    dsimp only
    rw [ite_eq_left (may_extend good sub h)]
    exact List.mem_cons_self ..
  | none =>
    unfold branches
    dsimp only
    rw [found]
    apply min_safe next
    intro row m
    obtain ⟨e,inc,rfl⟩:=List.mem_map.mp m
    obtain ⟨_,ok⟩:=List.mem_filter.mp inc
    obtain ⟨es,short⟩:=of_decide_eq_true ok
    have used := es.elim (fun h=>good.2.2.2.1 h) (fun h=>skel_mono sub h)
    have exactCount:=good.2.2.2.2.1 e used
    let A:=s.filter (fun t=>e⊆t);let G:=g.filter (fun t=>e⊆t)
    have outside : ¬G⊆A := by
      intro h
      have bad:=Finset.card_le_card h
      change atEdge g e≤atEdge s e at bad
      omega
    obtain ⟨f,gm,sm⟩:=Finset.not_subset.mp outside
    obtain ⟨fg,contains⟩:=Finset.mem_filter.mp gm
    have fresh : f∈g \ s := Finset.mem_sdiff.mpr ⟨fg,fun h=>sm (Finset.mem_filter.mpr ⟨h,contains⟩)⟩
    exact ⟨f,List.mem_filter.mpr ⟨may_extend good sub fresh,decide_eq_true contains⟩,fresh⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
