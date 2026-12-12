module

public import DiskCovering.N28.Lower.Minimality.Flat27.Matching
public import DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRouteData
meta import DiskCovering.N28.Lower.Minimality.Flat27.Matching
meta import DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRouteData

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators

abbrev Word := List Nat
def kind (x : Nat) := x/4
def advance (x : Nat) := x%4

/-- The code is the number of deep spokes followed by the advance. Every
test concerns adjacent entries of the same directed shell path. -/
def vertexOK (a b c : Nat) : Bool :=
  if kind b=0 then decide (advance b=3 ∧ kind a≠0 ∧ kind c≠0)
  else decide (5+(if 0<advance b then 1 else 0)≤
    (2+kind b+(if kind a=0 then 1 else 0)+(if kind c=0 then 1 else 0))+1+advance b)

def prefixOK (w : Word) : Bool :=
  let t := w.map kind
  let g := w.map advance
  let r := 9-w.length
  decide (t.headD 2=2 ∧ w.length≤9 ∧ g.sum≤16 ∧ 16≤g.sum+3*r ∧
    t.count 2≤2 ∧ 2≤t.count 2+r ∧ t.count 0≤1 ∧ g.count 0≤1 ∧ g.count 3≤1) &&
    ((List.range (w.length-2)).all fun j => vertexOK (w.getD j 0) (w.getD (j+1) 0) (w.getD (j+2) 0))

def finish (w : Word) : Bool :=
  let t := (w.map kind).filter (· != 0)
  let ds := (List.range t.length).filter (fun i => t.getD i 0=2)
  let dist := ds.getD 1 0-ds.getD 0 0
  decide (w.length=9 ∧ (w.map advance).sum=16 ∧ ds.length=2 ∧
    3≤dist ∧ dist≤5 ∧ 3≤t.length-dist ∧ t.length-dist≤5) &&
    vertexOK (w.getD 7 0) (w.getD 8 0) (w.getD 0 0) &&
    vertexOK (w.getD 8 0) (w.getD 0 0) (w.getD 1 0)

def pool : Nat → List Word
  | 0 => [[]]
  | n+1 => (pool n).flatMap fun w =>
      (((List.range 12).map fun x => w++[x]).filter prefixOK)

def roots := (pool 9).filter finish

structure Constraints (w : Word) : Prop where
  size : w.length=9
  digits : ∀ j : Fin w.length, w[j.val]<12
  initial : ∀ k≤w.length, 0<k → prefixOK (w.take k)=true
  cycle : finish w=true

theorem listed {w : Word} (h : Constraints w) : w∈roots := by
  have H (k : Nat) (hk : k≤w.length) : w.take k∈pool k := by
    induction k with
    | zero => simp [pool]
    | succ i ih =>
      have hi : i<w.length := by omega
      refine List.mem_flatMap.mpr ⟨w.take i,ih (by omega),List.mem_filter.mpr ⟨?_,h.initial _ hk (by omega)⟩⟩
      rw [List.take_succ_eq_append_getElem hi]
      exact List.mem_map.mpr ⟨w[i],List.mem_range.mpr (h.digits ⟨i,hi⟩),rfl⟩
  apply List.mem_filter.mpr
  refine ⟨?_,h.cycle⟩
  have last := H w.length le_rfl
  rw [List.take_length, h.size] at last
  exact last

def triple (a b c : Nat) : Finset (Fin 27) := {Fin.ofNat 27 a,Fin.ofNat 27 b,Fin.ofNat 27 c}

def faces (w : Word) : List (Finset (Fin 27)) :=
  let shell := List.range 9
  let mark (j : Nat) := kind (w.getD j 0)
  let g (j : Nat) := advance (w.getD j 0)
  let ownerStart (j : Nat) := ((w.take j).map advance).sum
  let core := shell.filter (fun j => mark j != 0)
  let ports := shell.filter (fun j => mark j=2)
  let belt := shell.flatMap fun j =>
    let s := ownerStart j
    ((List.range (g j)).map (fun k => triple ((s+k)%16) ((s+k+1)%16) (16+j))) ++
      [triple ((s+g j)%16) (16+j) (16+((j+1)%9))] ++
      (if mark j=0 then [triple (16+((j+8)%9)) (16+j) (16+((j+1)%9))] else [])
  let sectors := (List.range core.length).map fun k =>
    let i := core.getD k 0
    let j := core.getD ((k+1)%core.length) 0
    let deep := if ports.headD 0 ≤ i ∧ i < ports.getD 1 0 then 26 else 25
    triple (16+i) (16+j) deep
  belt ++ (ports.map (fun i => triple (16+i) 25 26)) ++ sectors

structure Route where
  word : Word
  key : Nat
  reverse : Nat
  labels : Array Nat

def readRoute : Exact.Certificate.CompactData.Reader Route := fun c => do
  let (w,c) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat c
  let (k,c) ← Exact.Certificate.CompactData.readNat c
  let (rev,c) ← Exact.Certificate.CompactData.readNat c
  let (labels,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  return (⟨w,k,rev,labels⟩,c)

def routes := (Exact.Certificate.CompactData.parse payload (Exact.Certificate.CompactData.readList readRoute)).getD []
def originalRows := twoDeepBlocks.flatMap (fun b => (decode b.1).getD [])
def Route.map (R : Route) (x : Fin 27) : Fin 27 := Fin.ofNat 27 (R.labels.getD x.val 0)
def Route.port (R : Route) (x : Fin 16) : Fin 16 := Fin.ofNat 16 (R.labels.getD x.val 0)

def ValidLabels (R : Route) : Prop :=
  R.labels.size = 27 ∧ R.reverse ≤ 1 ∧
  (∀ i : Fin 27, R.labels.getD i.val 27 < 27) ∧
  (∀ i : Fin 16, R.labels.getD i.val 16 < 16) ∧
  (∀ i j, R.map i=R.map j → i=j) ∧ (∀ i j, R.port i=R.port j → i=j) ∧
  (∀ i,R.map (onRim i)=onRim (R.port i)) ∧
  (if R.reverse=1 then ∀ i,nextOwner (R.port (nextOwner i))=R.port i
    else ∀ i,R.port (nextOwner i)=nextOwner (R.port i))

instance (R : Route) : Decidable (ValidLabels R) := by unfold ValidLabels; infer_instance

def ValidMap (R : Route) (r : Row) : Prop :=
  ValidLabels R ∧ ∀ t ∈ faces R.word, ∃ k, (DiskCovering.N28.Lower.Minimality.Flat27.Matching.triangle r k).image R.map = t

private def faceCheck (R : Route) (r : Row) : Bool :=
  let original := (List.finRange 36).map (fun k => (DiskCovering.N28.Lower.Minimality.Flat27.Matching.triangle r k).image R.map)
  (faces R.word).all (fun t => decide (t ∈ original))

private def verifyRow (R : Route) (r : Row) : Bool :=
  decide (r.key = R.key ∧ ValidLabels R) && faceCheck R r

private theorem verifyRow_sound {R : Route} {r : Row} (h : verifyRow R r = true) :
    ValidMap R r := by
  have ⟨labels, rows⟩ := Bool.and_eq_true_iff.mp h
  have valid : r.key = R.key ∧ ValidLabels R := of_decide_eq_true labels
  refine ⟨valid.2, ?_⟩
  intro t ht
  have hcheck := List.all_eq_true.mp rows t ht
  have hmem : t ∈ (List.finRange 36).map (fun k => (DiskCovering.N28.Lower.Minimality.Flat27.Matching.triangle r k).image R.map) :=
    of_decide_eq_true hcheck
  obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
  exact ⟨k, hk⟩

private def verify (rs : Array Row) (R : Route) : Bool :=
  (rs[R.key]?).any (verifyRow R)

set_option maxRecDepth 65536 in
private theorem complete : roots.all (fun w => routes.any (fun p => decide (p.word=w)))=true := by native_decide

set_option maxRecDepth 65536 in
private theorem checked : routes.all (verify originalRows.toArray)=true := by native_decide

theorem physical_row {w : Word} (h : Constraints w) :
    ∃ b∈twoDeepBlocks, ∃ rs,decode b.1=some rs ∧ ∃ r∈rs, ∃ R : Route,R.word=w ∧ ValidMap R r := by
  obtain ⟨R,hR,hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete w (listed h))
  have chk := List.all_eq_true.mp checked R hR
  cases hget : originalRows.toArray[R.key]? with
  | none => simp [verify,hget] at chk
  | some r =>
    have valid : ValidMap R r := verifyRow_sound (by simpa [verify,hget] using chk)
    have hm : r∈originalRows := List.mem_of_getElem? (by simpa using hget)
    obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hm
    cases hdec : decode b.1 with
    | none => simp [hdec] at hr
    | some rs =>
      exact ⟨b,hb,rs,hdec,r,by simpa [hdec] using hr,R,of_decide_eq_true hw,valid⟩

/-- Outer indices give the true positive responsibility order. The bounds
and links concern original face labels only, before any table row is chosen. -/
structure Chart {d : Fin 27 → Point} (C : BoundaryCycle d) (w : Word) where
  labels : Equiv.Perm (Fin 27)
  order : Fin 16 ≃ Fin C.count
  outer (i) : labels (onRim i)=C.owner (order i)
  step (i) : order (nextOwner i)=C.next (order i)
  edges (f : VoronoiFace d) (i j : Fin 27) : labels i∈f.val → labels j∈f.val → i≠j →
    ∃ t∈faces w,i∈t ∧ j∈t

theorem recognize {d : Fin 27 → Point} {C : BoundaryCycle d} {w : Word}
    (h : Constraints w) (H : Chart C w) :
    ∃ b∈twoDeepBlocks, ∃ rs, decode b.1=some rs ∧ ∃ r∈rs, Nonempty (DiskCovering.N28.Lower.Minimality.Flat27.Matching.Chart r C) := by
  obtain ⟨b,hb,rs,hd,r,hr,R,hw,labels,ht⟩ := physical_row h
  obtain ⟨_,_,_,_,hi,hj,ho,hs⟩ := labels
  have hmap : Function.Injective R.map := fun {_ _} e => hi _ _ e
  have hport : Function.Injective R.port := fun {_ _} e => hj _ _ e
  let P := Equiv.ofBijective R.map ⟨hmap,Finite.surjective_of_injective hmap⟩
  let Q := Equiv.ofBijective R.port ⟨hport,Finite.surjective_of_injective hport⟩
  refine ⟨b,hb,rs,hd,r,hr,⟨⟨P.trans H.labels,Q.trans H.order,?_,?_,?_⟩⟩⟩
  · intro i
    change H.labels (R.map (onRim i))=C.owner (H.order (R.port i))
    rw [ho,H.outer]
  · by_cases rev : R.reverse=1
    · rw [ite_eq_left rev] at hs
      exact Or.inr (fun i => (H.step (R.port (nextOwner i))).symm.trans (congrArg H.order (hs i)))
    · rw [ite_eq_right rev] at hs
      exact Or.inl (fun i => (congrArg H.order (hs i)).trans (H.step (R.port i)))
  · intro f i j hfi hfj hn
    obtain ⟨t,hm,hit,hjt⟩ := H.edges f (R.map i) (R.map j) hfi hfj (fun he => hn (hi _ _ he))
    rw [←hw] at hm
    obtain ⟨k,he⟩ := ht t hm
    rw [←he] at hit hjt
    obtain ⟨x,hx,hxi⟩ := Finset.mem_image.mp hit
    obtain ⟨y,hy,hyj⟩ := Finset.mem_image.mp hjt
    exact ⟨k,hi _ _ hxi ▸ hx,hi _ _ hyj ▸ hy⟩

end DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute
