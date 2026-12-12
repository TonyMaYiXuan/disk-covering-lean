module

public import DiskCovering.N28.Lower.B17.K9.Bodies

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.NineUnmarked
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Energy.Area.Network
open Classification.AnnularReading DiskCovering.N28.Lower.B17.K9.NineBodies
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt triangleCap)
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators

structure Action where
  flip : Bool
  shift : Fin 9
  swap : Bool
deriving Inhabited,DecidableEq

def perm (flip : Bool) (t : Fin 9) : Equiv.Perm (Fin 9) := by
  cases flip
  · exact Equiv.addLeft t
  · exact ⟨fun i=>t-i,fun i=>t-i,fun i=>by revert t i; decide +kernel,fun i=>by revert t i; decide +kernel⟩
def Action.index (p : Action):Equiv.Perm (Fin 9):=perm p.flip p.shift
def Action.node (p : Action) : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex→DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex
  | .rim i=>.rim (p.index i)
  | .deep side=>.deep (side != p.swap)
def Action.triangle (p : Action) : Triangle→Triangle
  | .ear i=>.ear (p.index i)
  | .pair b i j=> if p.flip then .pair (b != p.swap) (p.index j) (p.index i) else .pair (b != p.swap) (p.index i) (p.index j)
  | .port b i=>.port (b != p.swap) (p.index i)

theorem index_step (p : Action) (i : Fin 9) :
    p.index (i+1)=if p.flip then p.index i-1 else p.index i+1:=by
  have step : ∀ (flip : Bool) (t i : Fin 9),
      perm flip t (i+1) = (if flip then perm flip t i-1 else perm flip t i+1) := by
    decide +kernel
  exact step p.flip p.shift i

def SetOf (t : Triangle):Finset DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex:={t.vertices.1,t.vertices.2.1,t.vertices.2.2}
theorem mapped (p : Action) (t : Triangle) : (SetOf t).image p.node=SetOf (p.triangle t):=by
  have sub (i : Fin 9) : p.index (i-1)=if p.flip then p.index i+1 else p.index i-1:=by
    have prev : ∀ (flip : Bool) (t i : Fin 9),
        perm flip t (i-1) = (if flip then perm flip t i+1 else perm flip t i-1) := by
      decide +kernel
    exact prev p.flip p.shift i
  cases t <;> cases hf:p.flip <;> cases hs:p.swap <;>
    simp [SetOf,Action.triangle,Action.node,NineBodies.Triangle.vertices,index_step,sub,hf,hs,Finset.insert_comm,Finset.pair_comm]

def Action.tracks (p : Action) (w : List Nat):Bool:=(List.finRange 9).all fun i=>w.getD i.val 0==w.getD (p.index i).val 0

/-- The original localHit source specifies a boundary ear, a star sharing one
deep site, or a partial list of true faces on the two sides of the DDS edge. -/
structure Spec where
  word : Nat
  key : Nat
  start : Nat
  save : Nat
  caps : Bool
  a : Fin 9
  b : Fin 9
  fixed : List Triangle
deriving Inhabited

def Spec.cost (p : Spec):ℚ:=(p.save:ℚ)/10000
def Spec.endpoints (p : Spec):Shape:=⟨p.a,p.b,0⟩
def Spec.fit (p : Spec) (s : Shape) (move : Action) : Bool:=
  decide (p.save≤loss s) && p.fixed.all (fun t=>decide (sound s (move.triangle t))) &&
    (!p.caps || decide (p.a=s.a ∧ p.b=s.b ∧ move=⟨false,0,false⟩))

def shift (s : Spec) (a : Site):=siteAt (43+(a.val-s.start))
def inherited (s : Spec) (g : Fin 9→Nat) (a c : Site):Prop:=
  c.val<43 ∧ ((a.val<17 ∧ Classification.AnnularRodRows.rod 17 g a c) ∨
   (s.start≤a.val ∧ a.val<s.start+26 ∧ Classification.AnnularRodRows.rod 17 g (shift s a) c))
instance (s : Spec) (g : Fin 9→Nat) (a c : Site):Decidable (inherited s g a c):=by unfold inherited;infer_instance
def localLeg (s : Spec) (a c : Site):Bool:=decide (s.start+26≤a.val) &&
  (s.fixed[a.val-(s.start+26)]?).any (fun t=>[t.vertices.1,t.vertices.2.1,t.vertices.2.2].any (fun n=>n.site==c))

def Spec.test (s : Spec) (g : Fin 9→Nat):Charge→Bool
 | .rod a c _ l=>decide (l=1) && (decide (inherited s g a c) || localLeg s a c)
 | .upperArea as _ c=>decide ((as=cycle 17 17 ∧ c=37*triangleCap-s.cost) ∨
     (as=cycle 34 9 ∧ c=11*triangleCap-s.cost) ∨
     (s.caps=true ∧ ∃ side : Bool,as=arcs s.endpoints side ∧ c=(span s.endpoints side:ℚ)*triangleCap))
 | q=>Classification.AnnularRodRows.test 17 g q

def Labelled (s : Spec):Bool:=decide (43≤s.start ∧ s.start≤45 ∧ (s.caps=true → s.start=45)) &&
  s.fixed.all (fun t=>[t.vertices.1,t.vertices.2.1,t.vertices.2.2].all (fun i=>decide (i.site.val<s.start)))
instance : Inhabited Triangle :=⟨.ear 0⟩

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {r : Bool}
def Action.read (p : Action) {m : ℕ} (S : Reading 9 m r) : Reading 9 m (r != p.flip) := by
  refine ⟨p.index.trans S.map, fun i => ?_⟩
  have turn : finRotate 9 i = i + 1 := finRotate_apply i
  by_cases flip : p.flip = true
  · have prev : p.index (finRotate 9 i) = p.index i - 1 := by
      rw [turn, index_step, ite_eq_left flip]
    have h := S.step (p.index (finRotate 9 i))
    have next : finRotate 9 (p.index (finRotate 9 i)) = p.index i := by
      rw [finRotate_apply, prev, sub_add_cancel]
    rw [next] at h
    rw [flip]
    cases r
    · exact (show S.map (p.index i) =
        finRotate m (S.map (p.index (finRotate 9 i))) from h).symm
    · exact (show finRotate m (S.map (p.index i)) =
        S.map (p.index (finRotate 9 i)) from h).symm
  · have next : p.index (finRotate 9 i) = finRotate 9 (p.index i) := by
      rw [turn, index_step, ite_eq_right flip, finRotate_apply]
    have h := S.step (p.index i)
    rw [← next] at h
    rw [Bool.eq_false_iff.mpr flip]
    cases r <;> exact h

section
variable {S : Reading 9 A.rim.size r} (p : Action)

theorem move_word (h : p.tracks (word A S)=true) : word A (Action.read p S)=word A S:=by
  apply List.ext_getElem
  · simp [word]
  intro j hj hk
  let i : Fin 9:=⟨j,by simpa only [word,List.length_ofFn] using hk⟩
  have value (v : Fin 9) : (word A S).getD v.val 0 = A.advance (S.map v) := by
    unfold word
    have hv : v.val < (List.ofFn fun u : Fin 9 => A.advance (S.map u)).length := by simp
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hv,Option.getD_some,List.getElem_ofFn]
  have same := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange _))
  rw [value,value] at same
  have left : (word A (Action.read p S))[j] = A.advance (S.map (p.index i)) :=
    List.getElem_ofFn hj
  have right : (word A S)[j] = A.advance (S.map i) := List.getElem_ofFn hk
  exact left.trans (same.symm.trans right.symm)

end

variable {S : Reading 9 A.rim.size r} (X : Chart S)

def chartLabel : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex→Fin 28
  | .rim i=>A.rim.vertex (S.map i)
  | .deep b=>X.deep b

def originalFace (t : Triangle) (h : sound X.shape t) : VoronoiFace d := (X.face t h).choose

theorem originalMember (t : Triangle) (h : sound X.shape t) {i : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex} (hi : i∈SetOf t) :
    (chartLabel X) i∈((originalFace X) t h).val:=by
  unfold originalFace
  rw [(X.face t h).choose_spec]
  change chartLabel X i ∈ {chartLabel X t.vertices.1,chartLabel X t.vertices.2.1,chartLabel X t.vertices.2.2}
  rcases Finset.mem_insert.mp hi with rfl|tail
  · exact Finset.mem_insert_self _ _
  · rcases Finset.mem_insert.mp tail with rfl|last
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · obtain rfl := Finset.mem_singleton.mp last
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

variable (p : Action) (s : Spec) (O : Reading 17 C.count (r != p.flip))

def assignment (i : Site):Point:=
  if i.val<43 then Classification.AnnularRodRows.point A (Action.read p S) O i
  else if i.val<s.start then reflected (r != p.flip) (d ((chartLabel X) (p.node (.deep (decide (i.val=44))))))
  else if i.val<s.start+26 then Classification.AnnularRodRows.point A (Action.read p S) O (shift s i)
  else match s.fixed[i.val-(s.start+26)]? with
    | some t=>if h:sound X.shape (p.triangle t) then reflected (r != p.flip) ((originalFace X) (p.triangle t) h).witness else (0,0)
    | none=>(0,0)

theorem low (i : Site) (h : i.val<43):assignment X p s O i=Classification.AnnularRodRows.point A (Action.read p S) O i:=by simp [assignment,h]

theorem at_node (i : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex) (hi : i.site.val<s.start) :
    assignment X p s O i.site=reflected (r != p.flip) (d ((chartLabel X) (p.node i))):=by
  cases i with
  | rim j=>
    have small : (DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex.rim j).site.val<43:=by have hi:=j.isLt;change (34+j.val)%86<43;omega
    rw [low X p s O _ small]
    exact Classification.AnnularRodRows.rim A (Action.read p S) O (by decide) j
  | deep b=>cases b <;> simp_all [assignment,NineBodies.Vertex.site,Action.node,chartLabel,siteAt]

theorem leg (H : Faces A (Action.read p S) O) (hn : NormalizedCover d upperRadius) (ok : Labelled s=true)
    (valid : s.fit X.shape p=true) (a c : Site)
    (h : inherited s (fun i=>A.advance ((Action.read p S).map i)) a c ∨ localLeg s a c=true) :
    sqDist (assignment X p s O a) (assignment X p s O c)≤upperRadius^2 :=by
  have bound:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  rcases h with ⟨hc,(⟨ha,leg⟩|⟨lo,hi,leg⟩)⟩|localHit
  · rw [low X p s O _ (by omega),low X p s O _ hc]
    exact Classification.AnnularRodRows.leg A (Action.read p S) O H hn a c leg
  · rw [low X p s O _ hc]
    simp only [assignment,ite_eq_right (by omega : ¬a.val<43),ite_eq_right (by omega : ¬a.val<s.start),ite_eq_left hi]
    exact Classification.AnnularRodRows.leg A (Action.read p S) O H hn _ _ leg
  · obtain ⟨large,idx⟩:=Bool.and_eq_true_iff.mp localHit
    have la:=of_decide_eq_true large
    obtain ⟨t,atT,node⟩:=(Option.any_eq_true _ _).mp idx
    have inList:=List.mem_of_getElem? atT
    obtain ⟨v,hv,eq⟩:=List.any_eq_true.mp node
    have shape:=Bool.and_eq_true_iff.mp valid
    have sound':=of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp shape.1).2 t inList)
    have site:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t inList) v hv)
    rw [←beq_iff_eq.mp eq,at_node X p s O v site]
    simp only [assignment,ite_eq_right (by omega : ¬a.val<43),ite_eq_right (by omega : ¬a.val<s.start),ite_eq_right (by omega : ¬a.val<s.start+26),atT,dite_eq_left sound']
    rw [reflected_distance]
    apply cell_distance_le hn.covering
    apply ((originalFace X) (p.triangle t) sound').witness_mem hn.no_three_collinear
    apply originalMember X (p.triangle t) sound'
    rw [←mapped]
    exact Finset.mem_image.mpr ⟨v,by simpa [SetOf] using hv,rfl⟩

end
end DiskCovering.N28.Lower.B17.K9.NineUnmarked
