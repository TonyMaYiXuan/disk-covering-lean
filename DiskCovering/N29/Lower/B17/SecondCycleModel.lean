module

public import DiskCovering.N29.Lower.B17.SecondMetric
meta import DiskCovering.N29.Lower.B17.SecondMetric

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
open Geometry.Basic (length length_le_of_sq_le length_vsub_swap vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
noncomputable section

def handoverEdges (a b : Bool) : List (Nat×Nat) := (List.finRange (walk a b).length).flatMap fun j=>
  let s := (walk a b).get j
  [(85+j.val,17+(site s.left).val),(85+j.val,17+(site s.right).val)]
def graph (w : List Int) (a b : Bool) : List (Nat×Nat) :=
  ((rods faces w).filter (fun e=>decide (e.1<85 ∧ e.2<85)))++handoverEdges a b

structure Model (w : List Int) (a b : Bool) where
  z : Nat→Point
  base : Nat→Point
  u : Nat→ℝ
  phases : DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.Lift base u
  anchors : ∀ j,z (j%17)=vsmul (radiusOf false:ℝ) (boundaryPoint (u j))
  inner : ∀ j : Fin (walk a b).length,length (z (85+j.val))=(radiusOf true:ℝ)
  short : ∀ e∈graph w a b,length (vsub (z e.1) (z e.2))≤(maxLeg:ℝ)

theorem actual {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (vf : validFaces T.word=true)
    (physical : angular T.word d T.label r) : ∃ a b : Bool,Nonempty (Model T.word a b) := by
  classical
  obtain ⟨p,g,hg,rodsOK,_,_,_,sites⟩ := realize_original_word_sites D.incidences.recurs L.covering vf T.arcs T.faces_mem
  obtain ⟨u,lift⟩ := DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.lift_of_gaps hg
  obtain ⟨c,_,a,b,_,_,X,whereX,_⟩ := physical
  let k := (walk a b).length
  let z (i : Nat) := if i<85 then vsmul Q (p i) else if h : i-85<k then X ⟨i-85,h⟩ else (0,0)
  have base (i : Nat) (h : i<85) : z i=vsmul Q (p i) := by simp [z,h]
  have inner (j : Fin k) : z (85+j.val)=X j := by simp [z,k,j.isLt]
  have radius : ∀ j : Fin k,length (X j)=(radiusOf true:ℝ) := by
    intro j;obtain ⟨_,_,_,len,_⟩ := whereX j;simpa [radiusOf,innerRadius,boundary] using len
  have q0 : 0≤Q := by norm_num
  have leg : Q*r≤(maxLeg:ℝ) := (mul_le_mul_of_nonneg_left cap q0).trans (by norm_num [maxLeg,outerRadius,upperBound,Root.cap])
  refine ⟨a,b,⟨⟨z,p,u,lift,?_,fun j=>by rw [inner];exact radius j,?_⟩⟩⟩
  · intro j;rw [base _ (by omega),lift.point];norm_num [radiusOf,outerRadius,Q]
  intro e em
  rcases List.mem_append.mp em with old | fresh
  · obtain ⟨m,size⟩ := List.mem_filter.mp old
    obtain ⟨left,right⟩ := of_decide_eq_true size
    rw [base _ left,base _ right]
    have same : vsub (vsmul Q (p e.1)) (vsmul Q (p e.2))=vsmul Q (vsub (p e.1) (p e.2)) := by
      apply Prod.ext <;> dsimp [vsub,vsmul] <;> ring
    rw [same,length_vsmul_nonneg _ _ q0];exact (mul_le_mul_of_nonneg_left (rodsOK e m) q0).trans leg
  · obtain ⟨j,_,loc⟩ := List.mem_flatMap.mp fresh
    let s := (walk a b).get j
    obtain ⟨_,_,_,_,_,contacts⟩ := whereX j
    have legTo (v : Nat) (member : T.label (site v)∈[T.label (site s.left),T.label (site s.right)]) :
        length (vsub (z (85+j.val)) (z (17+(site v).val)))≤(maxLeg:ℝ) := by
      rw [inner,base _ (by have := (site v).isLt;omega),sites]
      exact (length_le_of_sq_le (p:=vsub _ _) (mul_nonneg q0 L.covering.1) (contacts _ member).2).trans leg
    rcases List.mem_cons.mp loc with same|tail
    · subst e;exact legTo s.left (by simp)
    · obtain rfl := List.mem_singleton.mp tail;exact legTo s.right (by simp)

def pathTest (G : List (Nat×Nat)) (v u : Nat) (path : List Nat) : Bool := decide
  (path.head?=some v ∧ path.getLast?=some u ∧ ∀ e∈path.zip path.tail,e∈G ∨ (e.2,e.1)∈G)

theorem rod_path {w : List Int} {a b : Bool} (M : Model w a b) {v u : Nat} {path : List Nat}
    (ok : pathTest (graph w a b) v u path=true) :
    length (vsub (M.z v) (M.z u))≤((path.length-1:Nat):ℝ)*(maxLeg:ℝ) := by
  obtain ⟨first,last,along⟩ := of_decide_eq_true ok
  apply Geometry.FiniteComplex.FiniteRodArc.list_path_distance _ _ _ _ _ first last
  intro e em
  rcases along e em with fwd|rev
  · exact M.short e fwd
  · rw [length_vsub_swap];exact M.short (e.2,e.1) rev

structure Pin where
  key : Nat
  ref : Nat
  inside : Bool
  path : List Nat
  deriving DecidableEq,Inhabited

def pinTest (w : List Int) (a b : Bool) (v : Pin) := if v.inside then
  decide (85≤v.key ∧ v.key<85+(walk a b).length ∧ v.path.length-1≤4) &&
  pathTest (graph w a b) (v.ref%17) v.key v.path
  else decide (v.key=v.ref%17)

theorem pin_sound {w : List Int} {a b : Bool} (M : Model w a b) (v : Pin) (ok : pinTest w a b v=true) :
    ∃ t : ℝ,M.z v.key=vsmul (radiusOf v.inside:ℝ) (boundaryPoint t) ∧ |t-M.u v.ref|≤(eps v.inside:ℝ) := by
  have trig : arcTest false true 4 (eps true)=true := by native_decide
  by_cases inner : v.inside=true
  · simp only [pinTest,inner,ite_true] at ok
    obtain ⟨bounds,ready⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,hi,num⟩ := of_decide_eq_true bounds
    let j : Fin (walk a b).length := ⟨v.key-85,by omega⟩
    have size := M.inner j
    have index : 85+j.val=v.key := by dsimp [j];omega
    rw [index] at size
    have positive : 0<(radiusOf true:ℝ) := by norm_num [radiusOf,innerRadius]
    obtain ⟨t,_,pt⟩ := Geometry.Radial.DiskRadialShadow.polar_turn (size.trans_gt positive)
    rw [size] at pt
    have short := (rod_path M ready).trans (mul_le_mul_of_nonneg_right
      (show ((v.path.length-1:Nat):ℝ)≤(4:Nat) by exact_mod_cast num) leg_nonnegative)
    obtain ⟨m,hm⟩ := modulo_bound trig (M.anchors v.ref) pt short
    refine ⟨t-m,?_,?_⟩
    · rw [inner,show boundaryPoint (t-(m:ℝ))=boundaryPoint t by
        simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift t (-m)];exact pt
    · rw [inner,show t-(m:ℝ)-M.u v.ref=t-M.u v.ref-m by ring];exact hm
  · have plain := Bool.eq_false_iff.mpr inner
    simp only [pinTest,plain] at ok
    refine ⟨M.u v.ref,?_,?_⟩
    · rw [of_decide_eq_true ok,plain];exact M.anchors _
    · simp [plain,eps]

end
end DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
