module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaCharge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (table)
open Geometry.Basic (cross dot)
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

def phaseCodes := (Exact.Certificate.PackedData.decode phaseRaw).getD #[]
def field (i : Fin numPhases) (k : ℕ) := phaseCodes.getD (7*i.val+k) 0
def phase (i : Fin numPhases) : Phase :=
  ⟨(field i 0:ℚ)/10^9,(field i 1:ℚ)/10^9,field i 2,field i 3,
    (field i 4:ℚ)/10^12,(field i 5:ℚ)/10^12,(field i 6:ℚ)/10^12⟩
def plainCodes := (Exact.Certificate.PackedData.decode plainRaw).getD #[]
def priceOffsets := (Exact.Certificate.PackedData.decode offsetRaw).getD #[]
def index (i : Id) := plainCodes.getD i.val (-1)
def start (k : ℕ) := (priceOffsets.getD k 0).toNat
def prices (j : Fin 416) : Array ℤ :=
  let chunk := (blocks[j.val/16]?).bind Exact.Certificate.PackedData.decode
  let o := start (16*(j.val/16))
  (chunk.getD #[]).extract (start j.val-o) (start (j.val+1)-o)
def patchIndex (j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PatchId) : Fin 416 := ⟨134+j.val,by omega⟩
def rowPhase (s : Phase) (t : Table) (i j : Slot) := s.lo≤ -entry t j i+Bridge.Receiver.BridgeLeaf.Window.wrap i j ∧
    entry t i j+Bridge.Receiver.BridgeLeaf.Window.wrap i j≤s.hi
instance (s : Phase) (t : Table) (i j : Slot) : Decidable (rowPhase s t i j) := by unfold rowPhase;infer_instance

def catalog (i : Id) (a b : Slot) :=
  let t := table i
  let lo := -entry t b a+Bridge.Receiver.BridgeLeaf.Window.wrap a b
  let hi := entry t a b+Bridge.Receiver.BridgeLeaf.Window.wrap a b
  (List.finRange numPhases).find? fun k => decide ((phase k).lo=lo ∧ (phase k).hi=hi)
def anchorCheck (i : Id) (a b : Slot) : Bool :=
  match catalog i a b with
  | some k => (phase k).checked && decide (rowPhase (phase k) (table i) a b)
  | none => false

theorem actual_phase {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}
    (K : CanonicalAnnulus Y) (i : Id) (eq : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (a b : Slot) (ok : anchorCheck i a b=true) :
    ∃ k : Fin numPhases,catalog i a b=some k ∧
      -((phase k).c:ℝ)*dot (anchor K a) (anchor K b)-((phase k).s:ℝ)*cross (anchor K a) (anchor K b)≤
        ((phase k).intercept:ℝ) := by
  cases same : catalog i a b with
  | none => simp only [anchorCheck,same,Bool.false_eq_true] at ok
  | some k =>
    obtain ⟨test,pair⟩ := Bool.and_eq_true_iff.mp (by simpa only [anchorCheck,same] using ok)
    have range : rowPhase (phase k) (table i) a b := of_decide_eq_true pair
    exact ⟨k,rfl,original_support K i eq hc hu a b _ test range.1 range.2⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
