module

public import DiskCovering.N29.Lower.Candidate.FlowRootRoles
public import DiskCovering.N29.Upper.CoreFaces
meta import DiskCovering.N29.Lower.Candidate.FlowRootRoles

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (PerturbationCurve circumcenter cross length_sq sqNorm vsub)
open Upper.Root Root Root.Contraction.Jets DiskCovering.N29.Lower.Candidate.FlowVariance DiskCovering.N29.Lower.Candidate.FlowRootData Exact.Interval
open scoped BigOperators

def regularExpr (f : Fin 41) : Fin 3 → JetExpr :=
  match contact f with
  | .triangle a b c =>
    let d := area (difference (pointExpr b) (pointExpr a)) (difference (pointExpr c) (pointExpr a))
    ![d*d,1,1]
  | .seam a b =>
    let p := pointExpr a
    let q := pointExpr b
    let d := norm (difference q p)
    let h := (norm q-norm p)/2
    let t := area (seamPoint p q) p-area (seamPoint p q) q
    ![d,d-h*h,t*t]

def regularCheck (f : Fin 41) (j : Fin 3) : Bool :=
  match (regularExpr f j).replay coordBox 29 with
  | some v => decide (0<v.v.lo)
  | none => false

theorem actual_regular : ∀ f j, regularCheck f j=true := by native_decide

noncomputable section
def ptVal (e : EP) (z : State) : Point := (e.1.val z,e.2.val z)

theorem ptVal_site (z : State) (i : Fin 29) : ptVal (pointExpr i) z=Root.center z i := by
  have hs (s : Slot) : (slotExpr s).val z=s.eval z := by
    cases s <;> simp [slotExpr,Slot.eval,Expr.val,val_nat]
  exact Prod.ext (hs _) (hs _)
theorem ptVal_sub (p q : EP) (z : State) : ptVal (difference p q) z = vsub (ptVal p z) (ptVal q z) := by
  exact Prod.ext (val_sub _ _ _) (val_sub _ _ _)
theorem val_area (p q : EP) (z : State) : (area p q).val z = cross (ptVal p z) (ptVal q z) := by
  simp [area,cross,ptVal,val_sub,val_mul]
theorem val_norm (p : EP) (z : State) : (norm p).val z = sqNorm (ptVal p z) := by
  simp [norm,sqNorm,ptVal,val_add,val_mul,pow_two]
theorem ptVal_tri (p q t : EP) (z : State) :
    ptVal (circumcenter p q t) z = Geometry.Basic.circumcenter (ptVal p z) (ptVal q z) (ptVal t z) := by
  apply Prod.ext <;> dsimp [circumcenter,Geometry.Basic.circumcenter,ptVal] <;>
    simp [difference,area,norm,val_div,val_add,val_sub,val_mul,val_nat,vsub,sqNorm,cross,pow_two] <;> ring
theorem ptVal_seam (p q : EP) (z : State) :
    ptVal (seamPoint p q) z = Upper.outerPoint (ptVal p z) (ptVal q z) := by
  have hs (a : JetExpr) : a.sqrt.val z=Real.sqrt (a.val z) := rfl
  apply Prod.ext <;> dsimp [ptVal,seamPoint,Upper.outerPoint] <;>
    simp [difference,norm,val_add,val_sub,val_div,val_mul,val_nat,hs,vsub,sqDist,sqNorm,pow_two] <;>
    congr 1 <;> ring_nf

def witnessAt (p : Sites) : Root.Contact → Point
  | .triangle a b c => Geometry.Basic.circumcenter (p a) (p b) (p c)
  | .seam a b => Upper.outerPoint (p a) (p b)

theorem witness_at (z : State) (f : Fin 41) :
    ptVal (witnessExpr f) z = witnessAt (Root.center z) (contact f) := by
  cases eq : contact f with
  | triangle a b c => simp [witnessExpr,witnessAt,eq,ptVal_tri,ptVal_site]
  | seam a b => simp [witnessExpr,witnessAt,eq,ptVal_seam,ptVal_site]

def Regular (p : Sites) : Contact → Prop
  | .triangle a b c => cross (vsub (p b) (p a)) (vsub (p c) (p a)) ≠ 0
  | .seam a b =>
    let d := sqDist (p a) (p b)
    let h := (sqNorm (p b)-sqNorm (p a))/2
    let q := Upper.outerPoint (p a) (p b)
    0<d ∧ 0<d-h*h ∧ cross q (p a)-cross q (p b)≠0

theorem root_regular (f : Fin 41) : Regular centers (contact f) := by
  have pos (j : Fin 3) : 0 < (regularExpr f j).val exactRoot := by
    have h := actual_regular f j
    unfold regularCheck at h
    cases eq : (regularExpr f j).replay coordBox 29 with
    | none => simp [eq] at h
    | some v =>
      have hh : 0<v.v.lo := of_decide_eq_true (by simpa only [eq] using h)
      exact Upper.positive_of_lower hh ((Expr.replay_sound coordBox exactRoot_spec.1 29 _ eq).1)
  have h := pos 0
  have h' := pos 1
  have h'' := pos 2
  cases eq : contact f with
  | triangle a b c =>
    simp [regularExpr,eq,val_mul,val_area,ptVal_sub,ptVal_site] at h
    change cross _ _ ≠ 0
    intro hz
    unfold centers at hz
    exact h hz
  | seam a b =>
    simp [regularExpr,eq,val_mul,val_sub,val_div,val_nat,val_area,val_norm,ptVal_sub,ptVal_site,ptVal_seam] at h h' h''
    have d : sqNorm (vsub (centers b) (centers a))=sqDist (centers a) (centers b) := by
      dsimp [sqNorm,sqDist,vsub]; ring
    change 0 < sqDist (centers a) (centers b) ∧ _ ∧ _
    refine ⟨d ▸ h,?_,?_⟩
    · rw [← d]
      unfold centers
      exact sub_pos.mpr h'
    · intro he
      unfold centers at he
      exact h'' he

def localSite (a : Contact) (j : Fin 3) : Fin 29 :=
  match a with
  | .triangle p q r => ![p,q,r] j
  | .seam p q => if j=0 then p else q

theorem critical_distance (p : Sites) (a : Contact) (h : Regular p a) (j : Fin 3) :
    sqDist (p (localSite a j)) (witnessAt p a) = contactAt p a := by
  have flip (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist]; ring
  rw [flip]
  cases a with
  | triangle a b c =>
    have he := Upper.circum_distance (p a) (p b) (p c) h
    have eq := Geometry.Basic.PerturbationCurve.circum_equidistant _ _ _ h
    fin_cases j
    · exact he
    · exact eq.1.symm.trans he
    · exact eq.2.symm.trans he
  | seam a b =>
    have he := Upper.outer_incidence _ _ h.1 h.2.1.le
    by_cases hj : j=0
    · simpa [witnessAt,localSite,hj,contactAt] using he.2.1
    · simpa [witnessAt,localSite,hj,contactAt] using he.2.2

def rootNodes (v : Node) : Point :=
  if h : v.val < 29 then centers ⟨v.val,h⟩
  else witnessAt centers (contact ⟨v.val-29,by omega⟩)

theorem node_start (e : Edge) : rootNodes (edge e).1=centers (site e) := by
  rw [critical_labels.1]
  simp [rootNodes,centreNode,(site e).isLt]
theorem node_finish (e : Edge) : rootNodes (edge e).2=witnessAt centers (contact (contactId e)) := by
  rw [critical_labels.1]
  simp [rootNodes,surface]

theorem root_node_anchors (i : Fin 17) :
    rootNodes ⟨53+i.val,by omega⟩=Upper.anchor exactRoot i := by
  have e : (⟨53+i.val,by omega⟩:Node) = surface ⟨24+i.val,by omega⟩ := by apply Fin.ext; dsimp [surface]; omega
  have onSurface (j : Fin 41) : rootNodes (surface j) = witnessAt centers (contact j) := by
    simp [rootNodes, surface]
  rw [e, onSurface, critical_labels.2.2.2.2 i]
  rfl

theorem node_contacts (e : Edge) : rodLength rootNodes e^2=radius^2 := by
  rw [rodLength,length_sq,node_start,node_finish]
  change sqDist _ _ = _
  have hs : site e=localSite (contact (contactId e)) (corner e) := critical_labels.2.2.1 e
  rw [hs,critical_distance _ _ (root_regular (contactId e))]
  unfold centers
  rw [full_value]
  exact exactRoot_spec.2.1 _

theorem root_node_potential : potential mass rootNodes radius = 0 :=
  potential_zero_at_contacts mass rootNodes radius mass_sum node_contacts

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
