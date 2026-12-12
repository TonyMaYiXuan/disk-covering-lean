module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineReceipts
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length sqNorm)

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.Geometry.UnitDiskVoronoi Energy.Schur.Exact.HermitianSchur Classification.OwnerRealizations
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical BigOperators
noncomputable section

def mirror (b : Bool) (v : Point) : Point:=if b then (v.1,-v.2) else v
theorem dist_mirror (b : Bool) (u v : Point) : sqDist (mirror b u) (mirror b v)=sqDist u v:=by
  cases b
  · rfl
  · dsimp [mirror,sqDist]
    ring
theorem norm_mirror (b : Bool) (u : Point) : sqNorm (mirror b u)=sqNorm u:=by
  cases b
  · rfl
  · dsimp [mirror,sqNorm]
    ring

private theorem cross_mirror_rev (u v : Point) : cross (mirror true u) (mirror true v)=cross v u := by
  dsimp [mirror,cross]
  ring

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)
def ownerIndex (a : Fin 17) (back : Bool) (i : Fin 17) : Fin D.B :=
  (if back then a-i else a+i).cast hb.symm
def pinIndex (a : Fin 17) (back : Bool) (i : Fin 17) : Fin D.B :=
  (if back then a-(i+1) else a+i).cast hb.symm

private theorem rotate (i : Fin 17) : D.boundary.next (i.cast hb.symm)=(i+1).cast hb.symm := by
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary];apply Fin.ext
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb,Fin.val_add,Fin.val_one,Fin.val_cast]

theorem endpoints (a i : Fin 17) (back : Bool) :
    (ownerIndex D hb a back i=pinIndex D hb a back i ∧
      ownerIndex D hb a back (i+1)=D.boundary.next (pinIndex D hb a back i)) ∨
    (ownerIndex D hb a back (i+1)=pinIndex D hb a back i ∧
      ownerIndex D hb a back i=D.boundary.next (pinIndex D hb a back i)) := by
  cases back
  · left;refine ⟨rfl,?_⟩
    simp only [ownerIndex,pinIndex,Bool.false_eq_true,ite_false]
    rw [rotate D hb, add_assoc]
  · right;refine ⟨rfl,?_⟩
    simp only [ownerIndex,pinIndex,ite_true]
    rw [rotate D hb, show a-(i+1)+1=a-i by rw [←sub_sub, sub_add_cancel]]

def beyond (i : Fin 88) : ℕ := if 71 ≤ i.val then i.val-71 else 87-i.val

private theorem beyond_node {i : ℕ} (hi : i<88) : beyond (node i)=i := by
  by_cases low : i<17
  · have bound : 71+i<88:=by omega
    simp only [beyond,node,ite_eq_left low,Fin.val_ofNat,Nat.mod_eq_of_lt bound,
      ite_eq_left (by omega : 71≤71+i)]
    omega
  · have bound : 87-i<88:=by omega
    simp only [beyond,node,ite_eq_right low,Fin.val_ofNat,Nat.mod_eq_of_lt bound,
      ite_eq_right (by omega : ¬71≤87-i)]
    omega

/-- The original switch, site and positive-face labels of one price subnetwork.
Only the centers below the first witness are referenced. Shell roles may coincide. -/
structure Chart (s : Source) where
  start : Fin 17
  back : Bool
  first : 34≤s.witnessStart
  last : s.witnessStart+s.faces.length≤88
  site : ℕ→Fin D.m
  owner : ∀i : Fin 17,site (17+i.val)=D.boundary.owner (ownerIndex D hb start back i)
  face : ℕ→D.Face
  corners : ∀ t i,(t,i)∈s.faces.zipIdx → ∀v∈[t.1,t.2.1,t.2.2],
    17≤v ∧ v<s.witnessStart ∧ site v∈(face i).val

variable {s : Source} (C : Chart D hb s)

def raw (j : ℕ) : Node D :=
  if j<17 then .pin (pinIndex D hb C.start C.back (Fin.ofNat 17 j))
  else if j<s.witnessStart then .site (C.site j) else .joint (C.face (j-s.witnessStart))

def point (i : Fin 88) := mirror C.back (raw D hb C (beyond i)).point

theorem site (j : ℕ) (small : 17≤j) (below : j<s.witnessStart) :
    point D hb C (node j)=mirror C.back (D.center (C.site j)) := by
  have upper:=C.last
  simp [point,beyond_node (by omega : j<88),raw,Nat.not_lt.mpr small,below,Classification.OwnerRealizations.Node.point]

theorem pin (i : Fin 17) :
    point D hb C (node i.val)=mirror C.back (D.boundary.switch (pinIndex D hb C.start C.back i)) := by
  have range:=i.isLt
  simp [point,beyond_node (by omega : i.val<88),raw,range,Classification.OwnerRealizations.Node.point]

theorem witness {j : ℕ} (hj : j<s.faces.length) :
    point D hb C (node (s.witnessStart+j))=mirror C.back (D.witness (C.face j)) := by
  have lower:=C.first
  have upper:=C.last
  have bound : s.witnessStart+j<88:=by omega
  simp [point,beyond_node bound,raw,show ¬s.witnessStart+j<17 by omega,
    show ¬s.witnessStart+j<s.witnessStart by omega,Classification.OwnerRealizations.Node.point]

theorem pin_unit (i : ℕ) (hi : i<17) : sqNorm (point D hb C (node i))=1 := by
  let j : Fin 17:=⟨i,hi⟩
  rw [show point D hb C (node i)=_ from pin D hb C j,norm_mirror]
  exact D.boundary.switch_unit _

theorem rods (hr : D.rho≤(U:ℝ)) {e : Edge} (mem : e∈s.edges) :
    sqDist (point D hb C (node e.1)) (point D hb C (node e.2))≤(U:ℝ)^2 := by
  have R2:=pow_le_pow_left₀ D.radius_nonneg hr 2
  rcases List.mem_append.mp mem with outer|inner
  · obtain ⟨j,jm,h⟩:=List.mem_flatMap.mp outer
    have jlt:=List.mem_range.mp jm
    let i : Fin 17:=⟨j,jlt⟩
    let anchor:=pinIndex D hb C.start C.back i
    have pay (k : Fin 17) (side : ownerIndex D hb C.start C.back k=anchor ∨
        ownerIndex D hb C.start C.back k=D.boundary.next anchor) :
        sqDist (point D hb C (node j)) (point D hb C (node (17+k.val)))≤(U:ℝ)^2:=by
      have below:=C.first
      rw [show point D hb C (node j)=_ from pin D hb C i,site D hb C _ (by omega) (by have:=k.isLt;omega),
        dist_mirror,C.owner]
      rcases side with e|e
      · rw [e];exact (Incident.before (D:=D) anchor).bound.trans R2
      · rw [e];exact (Incident.after (D:=D) anchor).bound.trans R2
    have either:=endpoints D hb C.start i C.back
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq|eq
    · subst e;exact pay i (by tauto)
    · subst e
      have sum : (i+1).val=(j+1)%17:=by simp [i,Fin.val_add]
      rw [←sum]
      exact pay (i+1) (by tauto)
  · obtain ⟨⟨t,i⟩,hit,choice⟩:=List.mem_flatMap.mp inner
    have ilt:=(List.mem_zipIdx' hit).1
    have one (v : ℕ) (hv : v∈[t.1,t.2.1,t.2.2]) :
        sqDist (point D hb C (node (s.witnessStart+i))) (point D hb C (node v))≤(U:ℝ)^2:=by
      obtain ⟨base,below,face⟩:=C.corners t i hit v hv
      rw [witness D hb C ilt,site D hb C _ base below,dist_mirror];exact (D.witness_rods (C.face i) face).trans R2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    rcases choice with rfl|rfl|rfl <;> exact one _ (by simp)

theorem eval_line (z : Fin 88→Point) (p : ℚ) (es : List (ℕ×ℕ)) :
    eval z (es.map (fun e=>(p/2,.cross (node e.1) (node e.2))))=
      (p:ℝ)/2*(es.map (fun e=>cross (z (node e.1)) (z (node e.2)))).sum := by
  induction es with
  | nil => simp [eval]
  | cons e es ih => simp [eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,ih];ring

theorem floor (hu : D.rho<upperRadius) : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤eval (point D hb C) objective := by
  let V:=fun i : Fin 17=>D.boundary.switch (i.cast hb.symm)
  let F:=fun i : Fin 17=>cross (V i) (V (i+1))
  have orig : (∑i : Fin 17,F i)=∑i,cross (D.boundary.switch i) (D.boundary.switch (D.boundary.next i)):=by
    simpa only [F,V,finCongr_apply,←rotate D hb] using Equiv.sum_comp (finCongr hb.symm)
      (fun i=>cross (D.boundary.switch i) (D.boundary.switch (D.boundary.next i)))
  have bound:=DiskCovering.N30.Lower.B17.FourDeep.anchor_area D hu
  rw [←orig] at bound
  have series : (List.range 17).zip ((List.range 17).tail++(List.range 17).take 1)=
      (List.finRange 17).map (fun i=>(i.val,(i+1).val)):=by decide
  rw [objective,cycle,eval_line,series,←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,pin,Rat.cast_one]
  suffices eq : (∑i : Fin 17,cross (mirror C.back (D.boundary.switch (pinIndex D hb C.start C.back i)))
      (mirror C.back (D.boundary.switch (pinIndex D hb C.start C.back (i+1)))))=∑i,F i by rwa [eq]
  cases back:C.back
  · have shift := Equiv.sum_comp (Equiv.addLeft C.start) F
    change (∑ i : Fin 17,cross (V (C.start+i)) (V ((C.start+i)+1)))=∑ i,F i at shift
    simpa only [mirror,pinIndex,back,Bool.false_eq_true,ite_false,V,add_assoc] using shift
  · have inverse (i : Fin 17) : C.start-(C.start-(i+1+1)+1+1)=i := by
      rw [←sub_sub, ←sub_sub, sub_sub_cancel, add_sub_cancel_right, add_sub_cancel_right]
    let E : Fin 17 ≃ Fin 17 :=
      ⟨fun i=>C.start-(i+1+1),fun i=>C.start-(i+1+1),inverse,inverse⟩
    calc
      _=∑ i,F (E i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hit : E i+1=C.start-(i+1) := by
          change C.start-(i+1+1)+1=_
          rw [←sub_sub, sub_add_cancel]
        change cross _ _ = cross (V (C.start-(i+1+1))) (V (E i+1))
        rw [hit]
        simp only [pinIndex,ite_true,cross_mirror_rev,V]
      _=_ := Equiv.sum_comp E F

def mount (hu : D.rho<upperRadius)
    (area : eval (point D hb C) s.area≤((s.capacity:ℝ)*(maximum:ℝ))*(U:ℝ)^2) : Mount s :=
  ⟨point D hb C,fun _ h=>rods D hb C hu.le h,pin_unit D hb C,area,floor D hb C hu⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
