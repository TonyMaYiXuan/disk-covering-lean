module

public import DiskCovering.N25.Lower.Classification.B14GraphCover
public import DiskCovering.N25.Lower.B14.Annulus.Shapes
public import DiskCovering.N25.Lower.Classification.B14Route
public import DiskCovering.Exact.Root.BoundedCompositions
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

/-! The selected route is independent of geometric prices. A short fan pair
uses its two actual shell labels. Other rows record a single orientation and
root. The five core families refer to canonical undirected edge demands;
each demand is transported to the original graph before using its matrix. -/

namespace DiskCovering.N25.Lower.Classification.B14WordCover

open DiskCovering.N25.Lower.Classification.B14GraphCover DiskCovering.N25.Lower.Classification.B14AnnularForm DiskCovering.N25.Lower.Classification.B14FullDiagram DiskCovering.N25.Lower.Classification.B14Route

structure Pick where
  index : Nat
  place : DiskCovering.N25.Lower.Classification.B14Route.Map
  deriving Inhabited

structure Choice where
  pick : Pick
  need : List Pair

structure Family where
  k : Nat
  choices : List Choice
  «variables» : List Pair

def Family.checked (f : Family) : Bool :=
  DiskCovering.N25.Lower.Classification.B14GraphCover.check f.k (f.choices.map Choice.need) f.variables (initial f.k)

theorem Family.sound (f : Family) (ok : f.checked=true) (G : Network) (hg : DiskCovering.N25.Lower.Classification.B14GraphCover.Original f.k G) :
    ∃ c∈f.choices,supports G c.need=true := by
  obtain ⟨row,hr,hit⟩ := checked_cover hg _ _ _ (initial_admits hg) ok
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact ⟨c,hc,hit⟩

def compose (a b : DiskCovering.N25.Lower.Classification.B14Route.Map) : DiskCovering.N25.Lower.Classification.B14Route.Map :=
  ⟨a.owner b.start,Bool.xor a.reflected b.reflected,b.inner.map (fun n=>a.inner[n]!)⟩

def perm (m : DiskCovering.N25.Lower.Classification.B14Route.Map) (i : Vertex) : Vertex := ⟨m.inner[i.val]!%11,by omega⟩

def demandNet (p : Vertex → Vertex) (L : List Pair) : Network := fun a b=>
  L.any (fun e=>decide ((a=p e.1 ∧ b=p e.2) ∨ (b=p e.1 ∧ a=p e.2)))

theorem demand_le {k : Nat} {G : Network} (hg : DiskCovering.N25.Lower.Classification.B14GraphCover.Original k G)
    (p : Vertex → Vertex) (L : List Pair) (ht : supports (fun i j=>G (p i) (p j)) L=true) :
    Ordered (demandNet p L) G := by
  intro a b hab
  obtain ⟨e,he,eq⟩ := List.any_eq_true.mp hab
  have ed := List.all_eq_true.mp ht e he
  rcases of_decide_eq_true eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ed
  · rw [hg.symm]; exact ed

def noEdges : Network := fun _ _=>false

def castNet {k d : Nat} (n : k+d=11) (G : Network) (i j : Fin (k+d)) :=
  G (Fin.cast n i) (Fin.cast n j)

variable {k d : Nat} [NeZero k]

def ready (n : k+d=11) (w : Fin k→Nat) (G : Network) (c : Pick) : Bool :=
  match B14.Annulus.shapes[c.index]? with
  | some s=>decide (Fits w (castNet n G) c.place s)
  | none=>false

theorem fits_mono (n : k+d=11) (w : Fin k→Nat) {G H : Network} (h : Ordered G H)
    (m : DiskCovering.N25.Lower.Classification.B14Route.Map) (s : Shape) (f : Fits w (castNet n G) m s) : Fits w (castNet n H) m s := by
  refine ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1,?_⟩
  have edge (a b : Nat) : shellCore (castNet n G) a b=true → shellCore (castNet n H) a b=true := by
    by_cases ha : a<k+d
    · by_cases hb : b<k+d
      · simpa only [shellCore,castNet,dite_eq_left ha,dite_eq_left hb] using h (Fin.cast n ⟨a,ha⟩) (Fin.cast n ⟨b,hb⟩)
      · simp only [shellCore,dite_eq_left ha,dite_eq_right hb,imp_self]
    · simp only [shellCore,dite_eq_right ha,imp_self]
  intro t ht
  have src := f.2.2.2.2 t ht
  obtain ⟨left,tail⟩ := Bool.and_eq_true_iff.mp src
  obtain ⟨good,ab⟩ := Bool.and_eq_true_iff.mp left
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨good,edge _ _ ab⟩,?_⟩
  rcases Bool.or_eq_true_iff.mp tail with ca|both
  · exact Bool.or_eq_true_iff.mpr (Or.inl ca)
  · obtain ⟨bc,ca⟩ := Bool.and_eq_true_iff.mp both
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨edge _ _ bc,edge _ _ ca⟩))

theorem ready_sound (n : k+d=11) (w : Fin k→Nat) {G H : Network} (h : Ordered G H)
    (c : Pick) (ok : ready n w G c=true) :
    ∃ (s : Shape) (m : DiskCovering.N25.Lower.Classification.B14Route.Map),s∈B14.Annulus.shapes ∧ Fits w (castNet n H) m s := by
  cases eq : B14.Annulus.shapes[c.index]? with
  | none => simp only [ready,eq,Bool.false_eq_true] at ok
  | some s =>
    exact ⟨s,c.place,List.mem_iff_getElem?.mpr ⟨_,eq⟩,fits_mono n w h c.place s
      (of_decide_eq_true (by simpa only [ready,eq] using ok))⟩

inductive Route where
  | easy (pick : Pick)
  | family (slot : Nat) (root : DiskCovering.N25.Lower.Classification.B14Route.Map)
  deriving Inhabited

def binFind (tab : Array Int) (key : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,lo,hi =>
    if hi≤lo then 0 else
      let mid := (lo+hi)/2
      let item := (tab[mid]!).toNat
      if item/10000=key then item%10000 else if key < item/10000 then binFind tab key fuel lo mid
      else binFind tab key fuel (mid+1) hi

def allLabels (w : Fin k→Nat) (j : Nat) (rev : Bool) : DiskCovering.N25.Lower.Classification.B14Route.Map :=
  let i := rim (k:=k) j
  let n := DiskCovering.N25.Lower.Classification.B14FullDiagram.startSum w i.val + if rev then w i else 0
  ⟨outer n,rev,(List.range 11).toArray.map (fun h=>
    if h<k then if rev then (i.val+k-h)%k else (i.val+h)%k else h)⟩

def choose (tab : Array Int) (w : Fin k→Nat) : Route :=
  match (List.finRange k).filter (fun i=>w i=3) with
  | a::b::_ =>
    let delta := DiskCovering.N25.Lower.Classification.B14FullDiagram.startSum w b.val-DiskCovering.N25.Lower.Classification.B14FullDiagram.startSum w a.val
    let first := if delta≤7 then a else b
    let last := if delta≤7 then b else a
    .easy ⟨(if delta≤7 then delta else 14-delta)-3,
      ⟨outer (DiskCovering.N25.Lower.Classification.B14FullDiagram.startSum w first.val),false,#[first.val,last.val]⟩⟩
  | _ =>
    let key := (List.finRange k).foldl (fun n i=>4*n+w i) 0
    let ticket := binFind tab key 20 0 tab.size
    let id := ticket/32
    let root := allLabels w ((ticket%32)/2) (decide (ticket%2=1))
    if 256 ≤ id then .family (id-256) root else .easy ⟨id,root⟩

def checkRoute (families : List Family) (n : k+d=11) (w : Fin k→Nat) : Route → Bool
  | .easy c=>ready n w noEdges c
  | .family idx root=>
    match families[idx]? with
    | none=>false
    | some f=>(decide (f.k=k) && decide (Relabels k (perm root))) &&
        f.choices.all (fun c=>ready n w (demandNet (perm root) c.need)
          ⟨c.pick.index,compose root c.pick.place⟩)

theorem checkRoute_sound (families : List Family) (hF : ∀f∈families,f.checked=true) (n : k+d=11)
    (w : Fin k→Nat) (G : Network) (hG : DiskCovering.N25.Lower.Classification.B14GraphCover.Original k G) (r : Route)
    (ok : checkRoute families n w r=true) :
    ∃ (s : Shape) (m : DiskCovering.N25.Lower.Classification.B14Route.Map),s∈B14.Annulus.shapes ∧ Fits w (castNet n G) m s := by
  cases r with
  | easy c => exact ready_sound n w (G:=noEdges) (fun _ _ h=>nomatch h) c ok
  | family idx root =>
    cases eq : families[idx]? with
    | none => simp only [checkRoute,eq,Bool.false_eq_true] at ok
    | some f =>
      have data := Bool.and_eq_true_iff.mp (by simpa only [checkRoute,eq] using ok)
      have side := Bool.and_eq_true_iff.mp data.1
      have kp : f.k=k := of_decide_eq_true side.1
      have hg := reindex hG (perm root) (of_decide_eq_true side.2)
      obtain ⟨c,hc,ht⟩ := f.sound (hF f (List.mem_iff_getElem?.mpr ⟨_,eq⟩)) _ (by simpa only [kp] using hg)
      exact ready_sound n w (demand_le hG _ _ ht) _ (List.all_eq_true.mp data.2 c hc)

end DiskCovering.N25.Lower.Classification.B14WordCover
