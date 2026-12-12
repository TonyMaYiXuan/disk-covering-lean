module

public import DiskCovering.N29.Lower.B15.Four.ShortcutExit
public import DiskCovering.N29.Lower.B15.K10.DiamondData
meta import DiskCovering.N29.Lower.B15.Four.ShortcutExit
meta import DiskCovering.N29.Lower.B15.K10.DiamondData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.LastDiamond
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory (Source)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O read)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (BoundaryPair Drawing Edge H Triple Vertex anchorId boundary cell_input coreAt edgeOf faces graph graph_cast keep outer physical physical_cloud pivots verts)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S gAt)
open Geometry.Rod (orient)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.Energy DiskCovering.Energy.Graph Fin.NatCast
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain (low scale)
open Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net (mask mode ordered_phases whole_circle)
open scoped Classical BigOperators
abbrev Row := Fin 4
def slot (j : Row) : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.Slot := ⟨300+j.val/2,by omega⟩
def parity (j : Row) : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.Bit := ⟨j.val%2,by omega⟩
def vertex (j : Row) (i : H) (u : Nat) : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Vertex := ((graphData.getD (123*j.val+3*i.val+u) 0).toNat:Nat)
def face (j : Row) (i : H) : Triple := (vertex j i 0,vertex j i 1,vertex j i 2)
def edge (j : Row) := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.edgeOf (face j)
def money (j : Row) (e : Edge) : ℤ:=(((tariffData.getD (153*j.val+e.val) 0).toNat*scale):ℕ)
def input (j : Row):=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph (edge j) (money j))
def terminal (j : Row):=(DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=85) DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.pivots (input j)).getD #[]
def limit (j : Row) : ℚ:=(∑ e : Edge,(money j e:ℚ))*Root.cap^2
def cert (j : Row) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary:=15
  pivots:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.pivots
  input:=input j
  output:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph boundary (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep (terminal j)))
def checked (j : Row) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 70 (cert j) && decide (
    (∀ p,0≤DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep (terminal j) p) ∧ ∀ u v : O,limit j+1≤∑ p : BoundaryPair,
      2*(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep (terminal j) p:ℚ)*low (mode p) (mask p u) (mask p v))
private def checkedWith (j : Row) (a : Array (Array ℤ)) : Bool :=
  let c : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 := {
    boundary := 15
    pivots := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.pivots
    input := input j
    output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph boundary (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep a))
  }
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 70 c && decide (
    (∀ p, 0 ≤ DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep a p) ∧ ∀ u v : O, limit j + 1 ≤ ∑ p : BoundaryPair,
      2 * (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep a p : ℚ) * low (mode p) (mask p u) (mask p v))
private def checkedFast (j : Row) : Bool :=
  let a := terminal j
  checkedWith j a
private theorem checkedFast_eq (j : Row) : checkedFast j = checked j := rfl
private theorem all_four_fast : ∀ j : Row, checkedFast j = true := by native_decide
theorem all_four : ∀ j : Row, checked j=true:= fun j =>
  (checkedFast_eq j) ▸ all_four_fast j
theorem atlas : ∀ (j : Row) (i : H),(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.central (face j i) ∨ DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.outer (face j i)) ∧
    (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.central (face j i) → (verts (face j i)).image (fun k=>DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.back (parity j) (coreAt k))
        ∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells (slot j)):=by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
theorem exclude (idx : Row) {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ))
    (src : ∀ j,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.central (face idx j) → (verts (face idx j)).image (fun i=>C.label (coreAt i))∈onBlock D.labels.1 Q) : False:=by
  obtain ⟨b,scalars⟩:=Bool.and_eq_true_iff.mp (all_four idx)
  obtain ⟨positive,pos⟩:=of_decide_eq_true scalars
  obtain ⟨z,qa,_,rods⟩:=physical_cloud C (face idx) (fun j=>cell_input C M _ (src j) (atlas idx j).1)
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at b
  have cut:=DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert idx) b z z (fun _ _=>rfl)
  have priced : weightedEnergy boundary (fun p=>(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep (terminal idx) p:ℝ)) z≤weightedEnergy (edge idx) (fun e=>(money idx e:ℝ)) z:=by
    simpa only [cert,input,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.graph_cast,networkEnergy_edgeNetwork] using cut
  have rods' : weightedEnergy (edge idx) (fun e=>(money idx e:ℝ)) z≤(limit idx:ℝ):=by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _=>mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ M.covering.1 cap 2))
      (by unfold money;positivity)
  have high:=priced.trans rods'
  change (∑ p : BoundaryPair,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep (terminal idx) p:ℝ)*sqDist (z (anchorId p.1)) (z (anchorId p.2)))≤_ at high
  simp only [qa] at high
  obtain ⟨b,phase⟩:=ordered_phases U.order
  have lower:=whole_circle (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep (terminal idx)) (limit idx) positive (fun p hp=>by simp [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.keep,hp]) pos
    U.order.degree_one (fun i=>⟨U.order.nonnegative i,U.order.capped i⟩) U.anchor phase
  exact lower.not_ge high

theorem original {v : S→Fin n} (E : Source D Q v) (hardId : E.id.val=6488 ∨ E.id.val=6489)
    {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (q14 : Q.card=14) (t : Bool) (a : S)
    (ord : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t a j)))) : False := by
  obtain ⟨b,f,h,scan,W,F,label⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.chart q14 E.physical E.outer E.deep C E.pose.1 t E.start a E.shell ord
  let j : Row:=⟨2*(E.id.val-6488)+b.val,by rcases hardId with h|h <;> have bb:=b.isLt <;> omega⟩
  have par : parity j=b := Fin.ext (by dsimp [parity,j];have h:=b.isLt;omega)
  have which : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph E.id=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells (slot j) := by
    have upper : ¬E.id.val<6188 := by omega
    unfold DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph
    rw [dite_eq_right upper]
    apply congrArg DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells
    apply Fin.ext
    dsimp [slot,j]
    have bb:=b.isLt
    omega
  apply exclude j F M cap
  intro i central
  have use:=(atlas j i).2 central
  rw [par,←which] at use
  have read:=Finset.mem_image_of_mem (fun f : Finset (Fin 14)=>f.image E.physical) use
  rw [E.faces] at read
  rw [Finset.image_image] at read
  have align : (fun k=>F.label (coreAt k)) = (⇑E.physical ∘ fun k=>DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.back b (coreAt k)) :=
    funext (fun k=>congrArg (fun e : Fin 14 ↪ Fin n=>e (coreAt k)) label)
  rw [align]
  exact read

end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.LastDiamond
