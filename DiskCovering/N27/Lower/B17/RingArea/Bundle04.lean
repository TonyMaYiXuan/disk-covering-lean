module

public import DiskCovering.N27.Lower.B17.RingArea.StarRows.Part01
public import DiskCovering.N27.Lower.B17.RingArea.TangentRows.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.StarRows

def certified : DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.Bank := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.collect [DiskCovering.N27.Lower.B17.RingArea.StarRows.Classification.Area17.StarRows00.certified, DiskCovering.N27.Lower.B17.RingArea.StarRows.Classification.Area17.StarRows01.certified, DiskCovering.N27.Lower.B17.RingArea.StarRows.Classification.Area17.StarRows02.certified, DiskCovering.N27.Lower.B17.RingArea.StarRows.Classification.Area17.StarRows03.certified, DiskCovering.N27.Lower.B17.RingArea.StarRows.Classification.Area17.StarRows04.certified]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.StarRows
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.TangentRows

def certified : DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent.Checked := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent.join [DiskCovering.N27.Lower.B17.RingArea.TangentRows.Classification.Area17.TangentRows00.certified, DiskCovering.N27.Lower.B17.RingArea.TangentRows.Classification.Area17.TangentRows01.certified, DiskCovering.N27.Lower.B17.RingArea.TangentRows.Classification.Area17.TangentRows02.certified, DiskCovering.N27.Lower.B17.RingArea.TangentRows.Classification.Area17.TangentRows03.certified, DiskCovering.N27.Lower.B17.RingArea.TangentRows.Classification.Area17.TangentRows04.certified]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.TangentRows
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open Residual.PhaseClosure DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

def vertex (v : Nat) : Fin 10 := ⟨v%10,Nat.mod_lt _ (by decide)⟩

def triangle (i : Fin 2002) (k : Nat) : Prop :=
  let a := vertex (k/100)
  let b := vertex ((k/10)%10)
  let c := vertex (k%10)
  let g := Residual.PhaseClosure.OneDeepCoreFramesNineData.original i
  centralIndices k=[a.val,b.val,c.val] ∧ g.adj a b=true ∧ g.adj b c=true ∧ g.adj c a=true

instance (i : Fin 2002) (k : Nat) : Decidable (triangle i k) := by
  unfold triangle
  infer_instance

def acceptsCore (i : Fin 2002) : Bool :=
  DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.StarRows.certified.val.any (fun keys => keys.all (fun k => decide (triangle i k)))

noncomputable section

variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)

def ActualCore (i : Fin 2002) : Prop :=
  ∀ a b : Fin 10,(Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj a b=true ↔
    VoronoiAdjacent C.centers
      (P.physical (Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 a))
      (P.physical (Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 b))

theorem excluded_core (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.fourth) (hw : P.word=word)
    (i : Fin 2002) (adj : ActualCore P i) (paid : acceptsCore i=true) : False := by
  obtain ⟨xs,hx,all⟩ := List.any_eq_true.mp paid
  have hc : C.ownerCycle.count=17 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=9 := P.D.size_eq_shell_card.trans h.2.1
  apply DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.StarRows.certified.property xs hx P hc h.2.2.1 hw
  intro k mem
  obtain ⟨ids,ab,bc,ca⟩ := (of_decide_eq_true (List.all_eq_true.mp all k mem) : triangle i k)
  exact face_of_core P hc hk h.2.2.1 i adj k _ _ _ ids ab bc ca

def Paid : Prop :=
  P.word=word ∧ ∃ i : Fin 2002, ActualCore P i ∧ acceptsCore i=true

theorem excluded (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.fourth) (paid : Paid P) : False := by
  obtain ⟨hw,i,hi,hp⟩ := paid
  exact excluded_core P h hw i hi hp

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star
end
