module

public import DiskCovering.N25.Lower.Classification.B14FullDiagram
public import DiskCovering.N25.Lower.Classification.B14ShapeTransport
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame

@[expose] public section

/-! A placement contains exactly one cyclic owner shift/reflection and one
map of the at most eleven central labels. Checking a placement only compares
the light original-face labels. -/

namespace DiskCovering.N25.Lower.Classification.B14Route
open DiskCovering.Geometry.Rod (orient orient_cyclic)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N25.Lower.Classification.B14FullDiagram DiskCovering.N25.Lower.Classification.B14AnnularForm DiskCovering.N25.Lower.Classification.B14ShapeTransport DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open scoped BigOperators

abbrev I := Fin 14
abbrev Tri := Nat × Nat × Nat

def triSet (t : Tri) : Finset Nat := {t.1,t.2.1,t.2.2}
def flip (t : Tri) : Tri := (t.2.2,t.2.1,t.1)
def reflectTri (r : Bool) (t : Tri) : Tri := if r then flip t else t
def valid (t : Tri) : Bool := decide (14≤t.1 ∧ t.1<39 ∧ 14≤t.2.1 ∧ t.2.1<39 ∧ 14≤t.2.2 ∧ t.2.2<39)

structure Map where
  start : I
  reflected : Bool
  inner : Array Nat
  deriving Inhabited

def Map.owner (m : Map) (i : I) : I :=
  if m.reflected then ⟨(m.start.val+14-i.val)%14,by omega⟩
  else ⟨(m.start.val+i.val)%14,by omega⟩

def Map.vertex (m : Map) (v : V) : Nat :=
  if v.val<28 then 14+(m.owner (outer (v.val-14))).val else 28+m.inner[v.val-28]!

def Map.tri (m : Map) (t : Triangle) : Tri := (m.vertex t.1,m.vertex t.2.1,m.vertex t.2.2)

variable {k : Nat} [NeZero k]

def bandList (w : Fin k → Nat) : List Tri :=
  (List.finRange k).flatMap fun j =>
    (List.range (w j)).map (fun t =>
      (14+(firstAt w j t).val,14+(firstAt w j (t+1)).val,28+j.val)) ++
    [(28+j.val,14+(firstAt w j (w j)).val,28+(finRotate k j).val)]

def turns (a : Tri) : List Tri := [a,(a.2.1,a.2.2,a.1),(a.2.2,a.1,a.2.1)]
def positiveBand (w : Fin k → Nat) : List Tri := (bandList w).flatMap turns

private theorem cycle_set {α : Type*} [DecidableEq α] (a b c : α) :
    ({a,b,c} : Finset α) = {b,c,a} := by
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

def shellCore {d : Nat} (G : Fin (k+d) → Fin (k+d) → Bool) (a b : Nat) : Bool :=
  if ha:a<k+d then if hb:b<k+d then G ⟨a,ha⟩ ⟨b,hb⟩ else false else false

def common {d : Nat} (G : Fin (k+d) → Fin (k+d) → Bool) (t : Tri) : Bool :=
  decide (28≤t.1 ∧ 28≤t.2.1 ∧ 28≤t.2.2) &&
  shellCore G (t.1-28) (t.2.1-28) &&
  (decide (t.2.2=t.1) || (shellCore G (t.2.1-28) (t.2.2-28) && shellCore G (t.2.2-28) (t.1-28)))

def Fits {d : Nat} (w : Fin k → Nat) (G : Fin (k+d) → Fin (k+d) → Bool)
    (m : Map) (s : Shape) : Prop :=
  s.chargeCore=false ∧
  (∀ t∈s.band++s.core,(∀v∈sites t,14≤v.val) ∧ valid (m.tri t)=true) ∧
  (∀ t∈s.band,reflectTri m.reflected (m.tri t)∈positiveBand w) ∧
  (s.band.map (fun t=>triSet (m.tri t))).Nodup ∧
  ∀ t∈s.core,common G (m.tri t)=true

instance {d : Nat} (w : Fin k → Nat) (G : Fin (k+d) → Fin (k+d) → Bool)
    (m : Map) (s : Shape) : Decidable (Fits w G m s) := by
  letI : ∀ t : Triangle, Decidable (∀ v ∈ sites t, 14 ≤ v.val) :=
    fun t => List.decidableBAll (fun v : V => 14 ≤ v.val) (sites t)
  letI : Decidable (∀ t ∈ s.band ++ s.core, (∀ v ∈ sites t, 14 ≤ v.val) ∧ valid (m.tri t) = true) :=
    List.decidableBAll (fun t => (∀ v ∈ sites t, 14 ≤ v.val) ∧ valid (m.tri t) = true) (s.band ++ s.core)
  letI : Decidable (∀ t ∈ s.band, reflectTri m.reflected (m.tri t) ∈ positiveBand w) :=
    List.decidableBAll (fun t => reflectTri m.reflected (m.tri t) ∈ positiveBand w) s.band
  letI : Decidable (∀ t ∈ s.core, common G (m.tri t) = true) :=
    List.decidableBAll (fun t => common G (m.tri t) = true) s.core
  dsimp only [Fits]
  infer_instance

noncomputable section
open scoped Classical
variable {ρ : ℝ} {C : Prepared25 ρ} {d : Nat} (A : Actual C k d) (hk : k+d=11)

include hk in
def site (n : Nat) : Fin C.m :=
  if n<28 then C.boundary.owner (A.index (outer (n-14)))
  else A.core ⟨(n-28)%(k+d),Nat.mod_lt _ (by omega)⟩

theorem site_outer (i : I) : site A hk (14+i.val)=C.boundary.owner (A.index i) := by
  have lt : 14+i.val<28 := by omega
  have e : outer (14+i.val-14)=i := Fin.ext (by simp [outer,Nat.mod_eq_of_lt i.isLt])
  simp only [site,lt,ite_true,e]

private theorem site_core (a : Fin (k+d)) : site A hk (28+a.val)=A.core a := by
  have h : ¬28+a.val<28 := by omega
  simp [site,h,Nat.mod_eq_of_lt a.isLt]

theorem inject_site {a b : Nat} (ha : 14≤a ∧ a<39) (hb : 14≤b ∧ b<39)
    (eq : site A hk a=site A hk b) : a=b := by
  have notOuter (i : I) (j : Fin (k+d)) : C.boundary.owner (A.index i)≠A.core j := by
    intro h
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (A.interior j)) (h ▸ C.boundary.owner_boundary _)
  by_cases x : a<28
  · let i : I := ⟨a-14,by omega⟩
    have ea : a=14+i.val := by dsimp [i]; omega
    by_cases y : b<28
    · let j : I := ⟨b-14,by omega⟩
      have eb : b=14+j.val := by dsimp [j]; omega
      rw [ea,eb,site_outer,site_outer] at eq
      exact ea.trans ((congrArg (fun l:I=>14+l.val) (A.index.injective (C.boundary.owner_injective eq))).trans eb.symm)
    · let j : Fin (k+d) := ⟨b-28,by omega⟩
      have eb : b=28+j.val := by dsimp [j]; omega
      rw [ea,eb,site_outer,site_core] at eq
      exact False.elim (notOuter i j eq)
  · let i : Fin (k+d) := ⟨a-28,by omega⟩
    have ea : a=28+i.val := by dsimp [i]; omega
    by_cases y : b<28
    · let j : I := ⟨b-14,by omega⟩
      have eb : b=14+j.val := by dsimp [j]; omega
      rw [ea,eb,site_core,site_outer] at eq
      exact False.elim (notOuter j i eq.symm)
    · let j : Fin (k+d) := ⟨b-28,by omega⟩
      have eb : b=28+j.val := by dsimp [j]; omega
      rw [ea,eb,site_core,site_core] at eq
      exact ea.trans ((congrArg (fun l:Fin (k+d)=>28+l.val) (A.core.injective eq)).trans eb.symm)

def physical (t : Tri) : Prop :=
  let a := site A hk t.1
  let b := site A hk t.2.1
  let c := site A hk t.2.2
  ({a,b,c}:Finset (Fin C.m))∈voronoiFaces C.center ∧ 0<orient (C.center a) (C.center b) (C.center c)

theorem on_band (t : Tri) (ht : t∈bandList A.g) : physical A hk t := by
  obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp ht
  rcases List.mem_append.mp hh with h | h
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    have v : 28+j.val=28+(DiskCovering.N25.Lower.Classification.GeneralCentralCore.shellVertex (d:=d) j).val := rfl
    dsimp only [physical,Prod.fst,Prod.snd]
    rw [site_outer,site_outer,v,site_core]
    exact A.fan j n (List.mem_range.mp hn)
  · obtain rfl := List.mem_singleton.mp h
    have a : 28+j.val=28+(DiskCovering.N25.Lower.Classification.GeneralCentralCore.shellVertex (d:=d) j).val := rfl
    have b : 28+(finRotate k j).val=28+(DiskCovering.N25.Lower.Classification.GeneralCentralCore.shellVertex (d:=d) (finRotate k j)).val := rfl
    dsimp only [physical,Prod.fst,Prod.snd]
    rw [site_outer,a,b,site_core,site_core]
    exact A.guard j

theorem on_positive (t : Tri) (ht : t∈positiveBand A.g) : physical A hk t := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ht
  have f := on_band A hk p hp
  simp only [turns,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact f
  · refine ⟨cycle_set (site A hk p.1) (site A hk p.2.1) (site A hk p.2.2) ▸ f.1,?_⟩
    exact (orient_cyclic _ _ _) ▸ f.2
  · refine ⟨(cycle_set (site A hk p.2.2) (site A hk p.1) (site A hk p.2.1)).symm ▸ f.1,?_⟩
    rw [orient_cyclic]
    exact f.2

theorem central_face (t : Tri) (validT : valid t=true) (ok : common A.graph t=true) :
    ∃ f : VoronoiFace C.center,(triSet t).image (site A hk)⊆f.val := by
  have aa := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have ab := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have tail := (Bool.and_eq_true_iff.mp ok).2
  have hv := of_decide_eq_true validT
  obtain ⟨a,b,c⟩ := t
  change 28≤a ∧ 28≤b ∧ 28≤c at aa
  change 14≤a ∧ a<39 ∧ 14≤b ∧ b<39 ∧ 14≤c ∧ c<39 at hv
  let i : Fin (k+d) := ⟨a-28,by omega⟩
  let j : Fin (k+d) := ⟨b-28,by omega⟩
  let l : Fin (k+d) := ⟨c-28,by omega⟩
  have ia : a=28+i.val := by dsimp [i]; omega
  have jb : b=28+j.val := by dsimp [j]; omega
  have lc : c=28+l.val := by dsimp [l]; omega
  have shell_true (u v : Fin (k+d)) : shellCore A.graph u.val v.val=true → A.graph u v=true := by
    simp only [shellCore,dite_eq_left u.isLt,dite_eq_left v.isLt,Fin.eta,imp_self]
  have ij : A.graph i j=true := shell_true i j ab
  have edge := (A.adj i j).mp ij
  have commonPoint (x : Fin (k+d)) (jx : A.graph j x=true) (xi : A.graph x i=true) :
      ({A.core i,A.core j,A.core x}:Finset (Fin C.m))∈voronoiFaces C.center :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points edge
      ((A.adj j x).mp jx) ((A.adj x i).mp xi)
  have base : (triSet (a,b,c)).image (site A hk)={A.core i,A.core j,A.core l} := by
    simp only [triSet,Finset.image_insert,Finset.image_singleton,ia,jb,lc,site_core]
  rw [base]
  rcases Bool.or_eq_true_iff.mp tail with eq | other
  · have ca : c=a := of_decide_eq_true eq
    have li : l=i := Fin.ext (congrArg (fun n:Nat=>n-28) ca)
    have inc := A.counts i j ij
    have positive : 0<(Finset.univ.filter (fun v=>A.graph i v=true ∧ A.graph j v=true)).card := by
      rw [inc]; split <;> decide
    obtain ⟨x,hx⟩ := Finset.card_pos.mp positive
    have e := (Finset.mem_filter.mp hx).2
    have xi := (A.adj x i).mpr ((A.adj i x).mp e.1).symm
    refine ⟨⟨_,commonPoint x e.2 xi⟩,?_⟩
    rw [li]
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    tauto
  · have bc := (Bool.and_eq_true_iff.mp other).1
    have ca := (Bool.and_eq_true_iff.mp other).2
    have jl : A.graph j l=true := shell_true j l bc
    have li : A.graph l i=true := shell_true l i ca
    exact ⟨⟨_,commonPoint l jl li⟩,Finset.Subset.rfl⟩

theorem Map.owner_injective (m : Map) : Function.Injective m.owner := by
  intro i j he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  have hr := m.start.isLt
  apply Fin.ext
  cases h : m.reflected <;> simp [Map.owner,h] at hv <;> omega

def Map.ownerEquiv (m : Map) : I ≃ I :=
  Equiv.ofBijective m.owner ⟨m.owner_injective,Finite.surjective_of_injective m.owner_injective⟩

theorem Map.next (m : Map) (i : I) : if m.reflected then m.owner (i+1)+1=m.owner i
    else m.owner (i+1)=m.owner i+1 := by
  have hi := i.isLt
  have hr := m.start.isLt
  cases h : m.reflected <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> apply Fin.ext
  all_goals
    simp only [Map.owner,h,ite_true,Bool.false_eq_true,ite_false,Fin.val_mk,Fin.val_add,Fin.val_one]
    omega

theorem in_range (t : Tri) (ht : valid t=true) {a : Nat} (ha : a∈triSet t) :
    14≤a ∧ a<39 := by
  have h := of_decide_eq_true ht
  change 14≤t.1 ∧ t.1<39 ∧ 14≤t.2.1 ∧ t.2.1<39 ∧ 14≤t.2.2 ∧ t.2.2<39 at h
  simp only [triSet,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> omega

theorem nodup_transfer {α β γ : Type*} (xs : List α) (f : α → β) (g : α → γ)
    (nd : (xs.map f).Nodup) (separate : ∀a∈xs,∀b∈xs,g a=g b → f a=f b) : (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ht := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      exact ht.1 (List.mem_map.mpr ⟨b,hb,separate b (by simp [hb]) a (by simp) he⟩)
    · exact ih ht.2 (fun a ha b hb he => separate a (by simp [ha]) b (by simp [hb]) he)

include hk in
def realize (m : Map) (s : Shape) (hit : Fits A.g A.graph m s) :
    DiskCovering.N25.Lower.Classification.B14ShapeTransport.Original C s := by
  let lab := fun v:V=>site A hk (m.vertex v)
  have imageEq (t : Triangle) :
      faceSites C lab t=(triSet (m.tri t)).image (site A hk) := by
    simp [faceSites,triSet,Map.tri,lab]
  have act : activeGeometry s=s.band := by simp [activeGeometry,hit.1]
  have phys (t : Triangle) (h : t∈s.band) : physical A hk (reflectTri m.reflected (m.tri t)) :=
    on_positive A hk _ (hit.2.2.1 t h)
  have inFaces (t : Triangle) (h : t∈s.band) : faceSites C lab t∈voronoiFaces C.center := by
    let moved := reflectTri m.reflected (m.tri t)
    have same : ({site A hk moved.1,site A hk moved.2.1,site A hk moved.2.2} : Finset (Fin C.m))=
        faceSites C lab t := by
      cases hx : m.reflected <;> ext v <;>
        simp only [moved,faceSites,lab,reflectTri,flip,hx,ite_false,ite_true,Bool.false_eq_true,
          Map.tri,Finset.mem_insert,Finset.mem_singleton]
      tauto
    exact same ▸ (phys t h).1
  refine ⟨m.ownerEquiv.trans A.index,m.reflected,?_,lab,?_,fun t ht=> (hit.2.1 t ht).1,?_,?_,?_,?_⟩
  · intro i
    have hn := m.next i
    cases hr : m.reflected
    · simp only [hr,Bool.false_eq_true,ite_false] at hn ⊢
      change A.index (m.owner (i+1))=C.boundary.next (A.index (m.owner i))
      rw [hn,A.next]
    · simp only [hr,ite_true] at hn ⊢
      change C.boundary.next (A.index (m.owner (i+1)))=A.index (m.owner i)
      rw [←A.next,hn]
  · intro i
    change site A hk (m.vertex (O i))=C.boundary.owner (A.index (m.owner i))
    have h : (O i).val<28 := by dsimp [O]; omega
    have e : outer ((O i).val-14)=i := Fin.ext (by simp [O,outer,Nat.mod_eq_of_lt i.isLt])
    rw [Map.vertex,ite_eq_left h,e,site_outer]
  · intro t ht
    rcases List.mem_append.mp ht with hb | hc
    · exact ⟨⟨_,inFaces t hb⟩,Finset.Subset.rfl⟩
    · rw [imageEq]
      exact central_face A hk _ (hit.2.1 t (List.mem_append_right _ hc)).2 (hit.2.2.2.2 t hc)
  · intro t ht
    exact inFaces t (act ▸ ht)
  · intro t ht
    have pos := (phys t (act ▸ ht)).2
    cases h : m.reflected <;>
      simpa only [h,Bool.false_eq_true,ite_false,ite_true,reflectTri,flip,Map.tri,lab,Prod.fst,Prod.snd] using pos
  · rw [act]
    apply nodup_transfer s.band (fun t=>triSet (m.tri t)) _ hit.2.2.2.1
    intro t ht u hu he
    rw [imageEq,imageEq] at he
    have validT := (hit.2.1 t (List.mem_append_left _ ht)).2
    have validU := (hit.2.1 u (List.mem_append_left _ hu)).2
    ext n
    constructor
    · intro hn
      have member := Finset.mem_image_of_mem (site A hk) hn
      rw [he] at member
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp member
      exact inject_site A hk (in_range _ validU hv) (in_range _ validT hn) eq ▸ hv
    · intro hn
      have member := Finset.mem_image_of_mem (site A hk) hn
      rw [←he] at member
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp member
      exact inject_site A hk (in_range _ validT hv) (in_range _ validU hn) eq ▸ hv

end
end DiskCovering.N25.Lower.Classification.B14Route
