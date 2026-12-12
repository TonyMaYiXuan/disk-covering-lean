module

public import DiskCovering.N29.Lower.Residual.Bridge.CoreRoute
public import DiskCovering.N29.Lower.Residual.Bridge.AreaCells

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Residual.Receiver (outer shell)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators Fin.NatCast
noncomputable section

abbrev N := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node
abbrev Tag := Fin 124
def shellN (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell i))
def ownerN (i : Slot) := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)
def areaCap : ℚ := 12990381057/10^10
def tax (g : Run→ℕ) : ℚ := if g 1=2 then 119/100 else if g 1=3 then 27/100 else 0
def full (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) := 39*areaCap-tax (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)
def central : ℚ := 11*areaCap
def portForm (h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H) : Terms 72 :=
  all fun i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S => all fun j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S =>
    weight (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.coeff h false i j) (atom (.scalar (shellN i) (shellN j)))++
    weight (-DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.coeff h true i j) (atom (.determinant (shellN i) (shellN j)))
def cell (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (e : Tag) : Terms 72 :=
  if h : e.val<118 then
    let edge := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.edge (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) ⟨e.val,h⟩
    atom (.sq edge.1 edge.2)
  else if e=118 then weight (1/central) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly shellN)
  else if e=119 then weight (1/full i) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly ownerN)
  else portForm ((e.val-120:ℕ):DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H)
def multiplierAt (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (c b : ℚ) (e : Tag) : ℚ :=
  if e=118 then c/central else if e=119 then b/full i else 1
def multiplier (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (e : Tag) : ℚ := multiplierAt i (11*(13/10)) (39*(13/10)) e
def coins (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (e : Tag) : ℚ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.original k e
def weighted (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) := all fun e : Tag => weight (coins k e) (cell i e)
def fee (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) : ℚ := ∑ e : Tag,coins k e*multiplier i e

theorem port_eval (z : N→Point) (h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H) : value z (portForm h)=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (z∘shellN) := by
  simp [portForm,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,sub_eq_add_neg]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem placed_at (R : Physical D x g) (_T : Remaining D Q hb x) (f : Bool) (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id)
    (same : sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) (ok : «matches» g f=true)
    (_A : Autonomous d mark r D.labels Q) (_M : CappedMinimum 29 n r d) (_W : CountWindow d r)
    (_hu : r≤(Root.cap:ℝ)) (_hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=9)
    (port : ∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2)
    (c b : ℚ) (shellCap : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centralPoly R f≤(c:ℝ)*r^2)
    (ownerCap : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.outerPoly R f≤(b:ℝ)*r^2)
    (rows : ∀ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).get j)∈centers (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) :
    ∃ (z : N→Point) (a : Slot→ℝ),OrderedAnchors (z∘DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor) a ∧
      ∀ e,value z (cell i e)≤(multiplierAt i c b e:ℝ)*r^2 := by
  obtain ⟨B,ha,hc⟩ := source_geometry R f ok
  let t := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)
  have actual (j : Fin 28) := B.face (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row (t.get j)) (by rw [same];exact rows j)
  choose v bound using actual
  let z := fun k : N => if h : k.val<17 then B.anchor ⟨k.val,h⟩ else if h' : k.val<44 then
    B.center ⟨k.val-17,by omega⟩ else v ⟨k.val-44,by omega⟩
  have qa (j) : z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)=B.anchor j := by simp [z,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor,j.isLt]
  have cen (j : Fin 27) : z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site j)=B.center j := by
    dsimp [z,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site]
    rw [dite_eq_right (by omega),dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by change 17 + j.val - 17 = j.val; omega)
  have wit (j : Fin 28) : z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.witness j)=v j := by
    dsimp [z,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.witness]
    rw [dite_eq_right (by omega),dite_eq_right (by omega)]
    congr 1
    exact Fin.ext (by change 44 + j.val - 44 = j.val; omega)
  have rods (e : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.E) : sqDist (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.edge t e).1) (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.edge t e).2)≤r^2 := by
    unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.edge
    split
    · simp only [cen,wit];apply bound;split_ifs <;> simp [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row]
    · simp only [cen,qa];split_ifs <;> first | exact (B.seam _).1 | exact (B.seam _).2
  have cp (j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) : z (shellN j)=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)) := by
    rw [shellN,cen,hc];rfl
  have op (j : Slot) : z (ownerN j)=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j) := by rw [ownerN,cen,hc];rfl
  have sc : value z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly shellN)≤(c:ℝ)*r^2 := by
    simpa only [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly_eval,cp,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centralPoly,Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches.flux9] using shellCap
  have ow : value z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly ownerN)≤(b:ℝ)*r^2 := by
    simpa only [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly_eval,op,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.outerPoly] using ownerCap
  have positive : 0<(full i:ℝ) := by unfold full tax areaCap;split_ifs <;> norm_num
  refine ⟨z,B.angle,by simpa only [Function.comp_def,qa] using B.order,fun e => ?_⟩
  by_cases early : e.val<118
  · have h1 : e≠118 := by intro eq;subst e;omega
    have h2 : e≠119 := by intro eq;subst e;omega
    simpa [cell,early,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,multiplierAt,h1,h2] using rods ⟨e.val,early⟩
  by_cases isC : e=118
  · subst e
    change value z (weight (1/central) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly shellN)) ≤ ((c/central:ℚ):ℝ)*r^2
    rw [value_weight,Rat.cast_div,Rat.cast_div,Rat.cast_one]
    have pos : 0<(central:ℝ) := by norm_num [central,areaCap]
    calc _ ≤ (1/(central:ℝ))*((c:ℝ)*r^2) := mul_le_mul_of_nonneg_left sc (by positivity)
         _ = _ := by ring
  by_cases isO : e=119
  · subst e
    change value z (weight (1/full i) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly ownerN)) ≤ ((b/full i:ℚ):ℝ)*r^2
    rw [value_weight,Rat.cast_div,Rat.cast_div,Rat.cast_one]
    calc _ ≤ (1/(full i:ℝ))*((b:ℝ)*r^2) := mul_le_mul_of_nonneg_left ow (by positivity)
         _ = _ := by ring
  simpa only [cell,early,dite_false,isC,isO,ite_false,multiplierAt,port_eval,Function.comp_def,cp,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.centerSite,
    DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside,one_mul,Rat.cast_one] using port ((e.val-120:ℕ):DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H)

theorem placed (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id)
    (same : sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (port : ∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2)
    (rows : ∀ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).get j)∈centers (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) :
    ∃ (z : N→Point) (a : Slot→ℝ),OrderedAnchors (z∘DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor) a ∧
      ∀ e,value z (cell i e)≤(multiplier i e:ℝ)*r^2 := by
  exact placed_at R T f i same ok A M W hu hn P hs port _ _
    (by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.charge_shell R T f ok A M W hu hn P hs)
    (by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.charge_owner R f hn) rows

theorem weighted_upper {r : ℝ} (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (z : N→Point)
    (non : ∀ e,0≤coins k e) (actual : ∀ e,value z (cell i e)≤(multiplier i e:ℝ)*r^2) :
    value z (weighted i k)≤(fee i k:ℝ)*r^2 := by
  simp only [weighted,value_all,value_weight,fee,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
  exact Finset.sum_le_sum (fun e _ => by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (actual e) (by exact_mod_cast non e))

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
