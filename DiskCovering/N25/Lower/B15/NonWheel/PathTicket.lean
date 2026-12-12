module

public import DiskCovering.N25.Lower.B15.NonWheel.PathProgram

@[expose] public section

/-! Certify an abstract path calculation once, then check each map of
its short graph paths against the marked original annulus. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.PathTicket
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior DiskCovering.N25.Lower.B15.NonWheel.PathProgram DiskCovering.N25.Lower.B15.NonWheel.PriceModel

structure Ticket where
  key : Fin 674
  row : Fin 58
  map : K8.Annulus.EightAnnulus.Layout.Map
  central : List DiskCovering.N25.Lower.B15.NonWheel.PriceModel.Edge
  marks : List Tip

abbrev Certified := {r : DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row // r.valid=true}
def Ticket.test (bank : Fin 58→Certified) (q : Ticket) : Bool :=
  let h := (bank q.row).val
  q.marks.all (fun tip=>h.need.all (fun e=>DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph.edge (K9.Exterior.NineExterior.WheelAtlas.word q.key)
    (required q.central) tip (q.map.apply e.1) (q.map.apply e.2)))

def Ticket.fires (q : Ticket) (i : Fin 674) (t : Core) (mark : Tip) : Bool :=
  decide (q.key=i ∧ mark∈q.marks) && q.central.all (fun e=>decide (t.edge e.1 e.2))

theorem Ticket.rejects {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB)
    (bank : Fin 58→Certified) (q : Ticket) (ok : q.test bank=true) (used : q.fires s.key s.core s.book.mark=true) : False := by
  obtain ⟨key,central⟩ := Bool.and_eq_true_iff.mp used
  obtain ⟨eqn,mark⟩ := of_decide_eq_true key
  let h := bank q.row
  have core (a b : Fin 10) (good : required q.central a b=true) :
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center ((K9.Exterior.NineExterior.FanBook.actualBook C D P hB s.map s.reversed).site (inner a))
        ((K9.Exterior.NineExterior.FanBook.actualBook C D P hB s.map s.reversed).site (inner b)) := by
    obtain l|r := of_decide_eq_true good
    · exact (s.matches a b).mp (of_decide_eq_true (List.all_eq_true.mp central (a,b) l))
    · exact ((s.matches b a).mp (of_decide_eq_true (List.all_eq_true.mp central (b,a) r))).symm
  have paid := List.all_eq_true.mp ok s.book.mark mark
  have wordEq : DiskCovering.N25.Lower.B15.NonWheel.FaceWindows.W C D P hB s.map s.reversed = K9.Exterior.NineExterior.WheelAtlas.word s.key := s.word_eq
  rw [eqn, ←wordEq] at paid
  apply DiskCovering.N25.Lower.B15.NonWheel.PathProgram.forbidden_if s.book h.val q.map h.property
  intro a b member
  exact DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph.genuine s.book core _ _ (List.all_eq_true.mp paid (a,b) member)

end DiskCovering.N25.Lower.B15.NonWheel.PathTicket
