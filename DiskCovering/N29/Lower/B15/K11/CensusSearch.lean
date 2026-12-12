module

public import DiskCovering.N29.Lower.B15.K11.CensusModel

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
open scoped BigOperators

def pool : List Face := Catalog.triples.filter (fun f=>decide (f∈admissible))
def two : List Face := ((List.finRange 14).flatMap (fun i=>(List.finRange 14).filterMap (fun j=>
  if j>i then some ({i,j}:Face) else none))).filter (fun e=>decide (e∈possibleEdges))
def available (s : Complex) (t : Face) : Bool :=
  let edges := t.powersetCard 2
  decide (t ∉ s) &&
    @decide (∀ e ∈ edges, atEdge s e < quota e)
      (@Finset.decidableDforallFinset Face edges (fun e _ => atEdge s e < quota e)
        (fun _ _ => inferInstance))
def choices (s : Complex) := pool.filter (available s)
def join (set : Complex) (t : Face) := decide (t∉set ∧ t.powersetCard 2⊆Catalog.skeleton set)
def forced (set : Complex) := pool.filter (join set)
def shortfalls (s : Complex) := two.filter (fun e=>decide
  ((e∈Catalog.boundary ∨ e∈Catalog.skeleton s) ∧ atEdge s e<quota e))
def minimumBranch (all : List Face) (rows : List (List Face)) :=
  rows.foldl (fun best row=>if row.length<best.length then row else best) all
def branchesFromHead (s : Complex) (head : Option Face) : List Face :=
  let opt:=choices s
  match head with
  | some t => if t∈opt then [t] else []
  | none => minimumBranch opt ((shortfalls s).map (fun e=>opt.filter (fun t=>decide (e⊆t))))
def branches (s : Complex) : List Face := branchesFromHead s (forced s).head?
def fits (s : Complex) := decide ((Catalog.skeleton s).card≤28 ∧ s.card+(forced s).toFinset.card≤15)

theorem pool_mem (t : Face) : t∈pool↔t∈admissible := by
  change t∈Catalog.triples.filter _↔_
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨List.mem_toFinset.mp (Finset.mem_filter.mp h).1,h⟩⟩
theorem skel_mono {s g : Complex} (sub : s⊆g) : Catalog.skeleton s⊆Catalog.skeleton g := by
  intro e m;obtain ⟨f,h,inc⟩:=Finset.mem_biUnion.mp m;exact Finset.mem_biUnion.mpr ⟨f,sub h,inc⟩
theorem row_mono {s g : Complex} (sub : s⊆g) (e : Face) : atEdge s e≤atEdge g e :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

theorem force_true {g s : Complex} (good : required g) (sub : s⊆g) {t : Face} (m : t∈forced s) : t∈g \ s := by
  obtain ⟨opt,ok⟩:=List.mem_filter.mp m
  obtain ⟨fresh,es⟩:=of_decide_eq_true ok
  have nh:=(Finset.mem_filter.mp (pool_mem t |>.mp opt)).1
  rw [all_triples] at nh
  obtain ⟨a,b,c,ab,ac,bc,eq⟩:=Finset.card_eq_three.mp (Finset.mem_powersetCard.mp nh).2
  have get {u v : Site} (su : u∈t) (sv : v∈t) (ne : u≠v) : ({u,v}:Face)∈Catalog.skeleton g :=
    skel_mono sub (es (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨su, Finset.singleton_subset_iff.mpr sv⟩,by simp [ne]⟩))
  have A : a∈t := by rw [eq];simp
  have B : b∈t := by rw [eq];simp
  have C : c∈t := by rw [eq];simp
  exact Finset.mem_sdiff.mpr ⟨by rw [eq];exact good.2.2.2.2.2.1 a b c (get A B ab) (get B C bc) (get C A ac.symm),fresh⟩

theorem always_fits {g s : Complex} (good : required g) (sub : s⊆g) : fits s=true := by
  apply decide_eq_true
  have e := (Finset.card_le_card (skel_mono sub)).trans_eq good.2.2.1
  have f : (forced s).toFinset.card≤(g \ s).card := Finset.card_le_card (fun _ h=>force_true good sub (List.mem_toFinset.mp h))
  have decomp:=Finset.card_sdiff_add_card_eq_card sub
  have n:=good.1
  exact ⟨e,by omega⟩

theorem may_extend {g s : Complex} (good : required g) (sub : s⊆g) {f : Face} (m : f∈g \ s) : f∈choices s := by
  obtain ⟨fg,fresh⟩:=Finset.mem_sdiff.mp m
  apply List.mem_filter.mpr
  refine ⟨(pool_mem f).mpr (good.2.1 fg), ?_⟩
  have edges : ∀ e ∈ f.powersetCard 2, atEdge s e < quota e := by
    intro e inF
    have sub' : insert f s⊆g := Finset.insert_subset_iff.mpr ⟨fg,sub⟩
    have count:=row_mono sub' e
    rw [good.2.2.2.2.1 e (Finset.mem_biUnion.mpr ⟨f,fg,inF⟩)] at count
    have yes:=(Finset.mem_powersetCard.mp inF).1
    have missing : f ∉ s.filter (fun t => e ⊆ t) := fun h => fresh (Finset.mem_filter.mp h).1
    simp only [atEdge, Finset.filter_insert, ite_eq_left yes, Finset.card_insert_of_notMem missing] at count
    change (s.filter (fun t => e ⊆ t)).card < quota e
    exact Nat.lt_of_succ_le count
  unfold available
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true fresh,
    @decide_eq_true _ (@Finset.decidableDforallFinset Face (f.powersetCard 2)
      (fun e _ => atEdge s e < quota e) (fun _ _ => inferInstance)) edges⟩

private theorem min_safe {a : List Face} {bs : List (List Face)} {P : Face→Prop}
    (first : ∃ t∈a,P t) (rows : ∀ b∈bs,∃ t∈b,P t) : ∃ t∈minimumBranch a bs,P t := by
  induction bs generalizing a with
  | nil => exact first
  | cons b bs ih =>
    apply ih
    · change ∃ t ∈ (if b.length < a.length then b else a), P t
      split <;> first | exact rows b (by simp) | exact first
    · exact fun r m=>rows r (by simp [m])

set_option maxRecDepth 4096 in
theorem has_branch {g s : Complex} (good : required g) (sub : s⊆g) (small : s.card<g.card) :
    ∃ t∈branches s,t∈g \ s := by
  have next : ∃ t∈choices s,t∈g \ s := by
    have k:=Finset.card_sdiff_add_card_eq_card sub
    obtain ⟨t,m⟩:=Finset.card_pos.mp (show 0<(g \ s).card by omega)
    exact ⟨t,may_extend good sub m,m⟩
  cases found : (forced s).head? with
  | some t =>
    have first : t ∈ forced s := List.mem_of_mem_head? (found ▸ rfl)
    have h := force_true good sub first
    have chosen : branches s = [t] := by
      unfold branches branchesFromHead
      rw [found]
      change (if t ∈ choices s then [t] else []) = [t]
      exact ite_eq_left (may_extend good sub h)
    refine ⟨t, ?_, h⟩
    rw [chosen]
    exact List.mem_singleton_self t
  | none =>
    unfold branches branchesFromHead
    rw [found]
    change ∃ t ∈ minimumBranch (choices s) ((shortfalls s).map
      (fun e => (choices s).filter (fun t => decide (e ⊆ t)))), t ∈ g \ s
    refine min_safe next ?_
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

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
