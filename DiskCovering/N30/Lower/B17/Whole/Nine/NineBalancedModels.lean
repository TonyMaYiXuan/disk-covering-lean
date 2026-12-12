module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry
open scoped BigOperators

abbrev Mask:=Finset Rim
def safe (m : Mask) := ∀i : Rim,i∈m → i+4∉m
instance (m : Mask) : Decidable (safe m):=by unfold safe;infer_instance
def colors : List Mask := ((List.finRange 512).map fun n=>
  Finset.univ.filter (fun i : Rim=>n.val.testBit i.val)).filter fun m=>decide (safe m)
def edges (m : Mask) : Mask := m.filter fun i=>i+1∈m
def covers (ms : List Mask) : Mask := ms.foldr (fun m s=>edges m ∪ s) ∅
def edges_count (ms : List Mask) := (ms.map (fun m=>(edges m).card)).sum

theorem colors_complete : ∀m : Mask,safe m → m∈colors ∧ (edges m).card≤3 := by native_decide

private theorem card_bound (ms : List Mask) (valid : ∀m∈ms,safe m) : (covers ms).card≤3*ms.length:=by
  induction ms with
  | nil=>simp [covers]
  | cons a ms ih=>
    have h:=(colors_complete a (valid a (by simp))).2
    have t:=ih (fun m hm=>valid m (by simp [hm]))
    have u:=Finset.card_union_le (edges a) (covers ms)
    simp only [List.length_cons]
    change (edges a∪covers ms).card≤_;omega

def available (n : ℕ) (taken : Mask) : List (List Mask) :=
  match n with
  | 0=>if taken=Finset.univ then [[]] else []
  | k+1=>colors.flatMap fun m=>
    let t:=taken ∪ edges m
    if Disjoint taken (edges m) ∧ 9≤t.card+3*k then
      (available k t).map (m::·) else []

theorem listed (ms : List Mask) (taken : Mask) (valid : ∀m∈ms,safe m)
    (all : taken ∪ covers ms=Finset.univ)
    (sum : taken.card+edges_count ms=9) : ms∈available ms.length taken:=by
  induction ms generalizing taken with
  | nil=>
    have h:taken=Finset.univ:=by simpa [covers] using all
    simp [available,h]
  | cons m ms ih=>
    have nValid : ∀a∈ms,safe a:=fun a h=>valid a (by simp [h])
    have aValid:=valid m (by simp)
    have tail : (taken∪edges m)∪covers ms=Finset.univ:=by
      simpa only [covers,List.foldr_cons,Finset.union_assoc] using all
    have ct : 9≤(taken∪edges m).card+(covers ms).card:=by
      have x:=Finset.card_union_le (taken∪edges m) (covers ms)
      rwa [tail,Finset.card_univ,Fintype.card_fin] at x
    have ds : taken.card+(edges m).card+edges_count ms=9:=by
      simpa [edges_count,Nat.add_assoc] using sum
    have tail_le (xs : List Mask) : (covers xs).card≤edges_count xs:=by
      induction xs with
      | nil=>simp [covers,edges_count]
      | cons a more ih'=>
        change (edges a∪covers more).card≤(edges a).card+edges_count more
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih' _)
    have both:=Finset.card_union_add_card_inter taken (edges m)
    have none : (taken∩edges m).card=0:=by have :=tail_le ms; omega
    have dis:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp none)
    have ctBound:=card_bound ms nValid
    have lim : 9≤(taken∪edges m).card+3*ms.length:=by omega
    have rest:=ih (taken∪edges m) nValid tail (by omega)
    apply List.mem_flatMap.mpr
    refine ⟨m,(colors_complete m aValid).1,?_⟩
    simp only [dis,lim,and_self,ite_true]
    exact List.mem_map.mpr ⟨ms,rest,rfl⟩

def pairIndex (a b : Deep) : ℕ :=
  if a=0 ∨ b=0 then max a.val b.val-1 else if a=1 ∨ b=1 then max a.val b.val+1 else 5
def dd (g : Fin 64) (a b : Deep) := decide (a≠b) && g.val.testBit (pairIndex a b)
structure Graph where
  masks : List Mask
  links : Fin 64
  deriving DecidableEq, Inhabited

def Graph.mask (g : Graph) (d : Deep) := g.masks.getD d.val ∅
def Graph.adj (g : Graph) : Vertex→Vertex→Bool
  | .inl i,.inl j=>ring i j
  | .inr d,.inl i | .inl i,.inr d=>decide (i∈g.mask d)
  | .inr d,.inr e=>dd g.links d e
def Graph.degree (g : Graph) (d : Deep) := (Finset.univ.filter fun v=>g.adj (.inr d) v).card
def Graph.common (g : Graph) (a b : Vertex) := (Finset.univ.filter fun v=>g.adj a v && g.adj b v).card
def Valid (g : Graph) := (∀d,4≤g.degree d) ∧
  (∀d e,dd g.links d e=true → ¬(g.degree d=4 ∧ g.degree e=4)) ∧
  (∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2)
instance (g : Graph) : Decidable (Valid g):=by unfold Valid;infer_instance

def code (v : Vertex) : Fin 13 := match v with
  | .inl i=>⟨i.val,by omega⟩ | .inr i=>⟨9+i.val,by omega⟩
def verts (g : Graph) : Finset (Finset Vertex) :=
  (Finset.univ.powersetCard 3).filter fun s=>s.checkAll fun a=>s.checkAll fun b=>decide (a=b) || g.adj a b

def triIndex (s : Finset (Fin 13)) : ℕ:=∑i∈s,2^i.val
def score (s : Mask) : ℕ:=∑i∈s,2^i.val
def triMask (n : ℕ) : Finset (Fin 13):=Finset.univ.filter fun v=>n.testBit v.val
private theorem decode_tri : ∀s : Finset (Fin 13),triMask (triIndex s)=s:=by native_decide
def sortCode (g : Graph) : List (Finset (Fin 13)) :=
  (((verts g).image fun s=>triIndex (s.image code)).sort (·≤·)).map triMask

theorem sortCode_mem (g : Graph) {s : Finset (Fin 13)} (hit : s∈sortCode g) :
    ∃t∈verts g,t.image code=s:=by
  obtain ⟨q,h,rfl⟩:=List.mem_map.mp hit
  obtain ⟨t,member,rfl⟩:=Finset.mem_image.mp (by simpa only [Finset.mem_sort] using h)
  exact ⟨t,member,(decode_tri _).symm⟩

def domains : List Graph := ((available 4 ∅).filter fun ms=>
  decide ((ms.map score).Pairwise (·≤·))).flatMap fun ms=>
    (List.finRange 64).filterMap fun e=>let g : Graph:=⟨ms,e⟩; if Valid g then some g else none

theorem listed_domain (g : Graph) (membership : g.masks∈available 4 ∅)
    (order : (g.masks.map score).Pairwise (·≤·)) (valid : Valid g) : g∈domains:=by
  apply List.mem_flatMap.mpr
  refine ⟨g.masks,List.mem_filter.mpr ⟨membership,decide_eq_true order⟩,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨g.links,by simp,?_⟩
  cases g
  simp_all

end DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedModels
