module

public import DiskCovering.N29.Lower.B17.K10.BoxRods

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
theorem mem_left {α β : Type} {x : α} {y : β} {l : List α} {r : List β} (h : (x,y)∈l.zip r) : x∈l:=by
  induction l generalizing r with
  | nil=>simp at h
  | cons a t ih=>
    cases r with
    | nil=>simp at h
    | cons b s=>
      rcases List.mem_cons.mp h with pair|rest
      · exact List.mem_cons.mpr (Or.inl (congrArg Prod.fst pair))
      · exact List.mem_cons_of_mem _ (ih rest)

structure Row where
  box : Window
  weights : List Nat
  scale : Nat
  ownerPrice : Nat
  diagonal : List Int
  compact : Bool
  deriving Inhabited
def priced (q : Leg×Nat) : Price:=⟨q.1.a,q.1.b,q.2,q.1.cost⟩
def form (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (s : Row) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm:=
  ⟨((legs k e s.box).zip s.weights).map priced,s.scale,s.ownerPrice,s.diagonal,s.compact⟩
def valid (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (s : Row) :=
  decide (s.weights.length=(legs k e s.box).length) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.budget (form k e s) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.positive (form k e s)
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}
theorem bill (P : Drawn T) (hr : 0≤r) (s : Row) (within : inside s.box T.word) :
    let f:=form T.pattern (ear src) s
    energy P.points f.priced≤(pathCharge f.priced:ℝ)*r^2 := by
  apply priced_energy_bound hr
  intro p mem
  obtain ⟨⟨leg,weight⟩,source,rfl⟩:=List.mem_map.mp mem
  exact every_leg P hr s.box within leg (mem_left source)

/-- A single exact result on the rectangle's own source matrix excludes every
actual in-window word. The physical prices follow symbolically from the
inclusive cut bounds, the two alternating contact cycles and the central faces. -/
theorem full_rectangle (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (s : Row)
    (checked : valid T.pattern (ear src) s=true) (within : inside s.box T.word) : False := by
  simp only [valid,Bool.and_eq_true] at checked
  exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.exclude_energy P L cap (form T.pattern (ear src) s) checked.2 checked.1.2 (bill P L.covering.1 s within)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
