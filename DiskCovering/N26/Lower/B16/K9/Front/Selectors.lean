module

public import DiskCovering.N26.Lower.B16.K9.Front.Original

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineFront
open Candidate Classification Classification.ActualCentral CentralRootBlock TwoLayerBoundaryCount CentralBarrier B16Ring

def spatialTable := B16CoreSpatial.packets.toArray
def greedyTable := B16NineGreedy.catalog.toArray
def linkedTable := B16NineLinked.charts.toArray

/-- The dictionary index is applied before inspecting the selected physical price. -/
def stoppedAt (w : List Nat) (c kind index : Nat) : Bool :=
  match kind with
  | 0 => !topology w c
  | 1 => !angular w c
  | 2 => spatialTable[index]?.any (fun e => e.fits (wordPins w) c)
  | 3 => greedyTable[index]?.any (fun e => e.word==w && e.supports c)
  | 4 => linkedTable[index]?.any (fun e =>
    e.active c (B16NineLinked.address w) (B16NineLinked.width w))
  | 5 => B16NineSigned.accepts w c
  | _ => false

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
  (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
  (single : deepSites D.center={A.root.val}) (cap : R≤workingUpper)

private theorem selected_mem {α : Type} {xs : List α} {i : Nat} {e : α}
    (h : xs.toArray[i]?=some e) : e∈xs :=
  List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using h)

include hm hb cut s9 ten full single cap in
theorem actual_stoppedAt (kind index : Nat) :
    stoppedAt (word D A hb cut) (centralCode D A hb cut) kind index≠true := by
  let w := word D A hb cut
  let c := centralCode D A hb cut
  intro yes
  match kind with
  | 0 => simp [stoppedAt,topology_ok D A hm hb cut s9 ten full cap] at yes
  | 1 => simp [stoppedAt,angular_ok D A hm hb cut s9 full cap] at yes
  | 2 =>
    cases h : spatialTable[index]? with
    | none => simp [stoppedAt,h] at yes
    | some e =>
      have fit : e.fits (positions D A hb cut) c=true := by simpa [stoppedAt,h,pins_eq,c] using yes
      exact B16CoreSpatial.actual_absent D A hb (by omega) cut cap e (selected_mem h) fit
  | 3 =>
    cases h : greedyTable[index]? with
    | none => simp [stoppedAt,h] at yes
    | some e =>
      have fit : e.word=w ∧ e.supports c=true := by simpa [stoppedAt,h,w,c,Bool.and_eq_true] using yes
      exact B16Caps.Fans.greedy D A hb full cut cap hm (by omega) (selected_mem h) fit.1 fit.2
  | 4 =>
    cases h : linkedTable[index]? with
    | none => simp [stoppedAt,h] at yes
    | some e =>
      exact B16NineLinked.at_cut A cut s9 hb cap hm ten full e (selected_mem h) (by simpa [stoppedAt,h] using yes)
  | 5 => exact B16NineSigned.actual_absent D A hm hb cut s9 ten full single cap yes
  | _+6 => simp [stoppedAt] at yes

end
end DiskCovering.N26.Residual.B16NineFront
