module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchLedger

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open DiskCovering.N29.Lower.Residual.Receiver (prices)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped Classical Fin.NatCast
noncomputable section

def sourceId (p : Key) : Id := ((DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p).toNat:Id)
def base (p : Key) (t : Vector Triple 26) (ph : Vector Phase 136) := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p)) t ph
def cheap (p : Key) := let id := sourceId p
  numeric (weightAt p) (family p (base p (faceTable (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)) (phaseTable id)))
def checked (p : Key) : Bool :=
  let id := sourceId p
  let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
  let t := faceTable w
  let ph := phaseTable id
  let b := family p (base p t ph)
  let c := weightAt p
  decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p=(id.val:ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind id=5 ∧ realRows w t ∧
    (prices (patchIndex p)).size=271+lengthExtra p+2*(extraFaces p).length) &&
    (shape p && (phaseValid id ph && (numeric c b && pd (combined (lift embed objective) c b))))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem exclude {p : Key} (ok : checked p=true) (K : CanonicalAnnulus Y) (same : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p))
    (paid : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K p) (hn : n=29) (dis : Disjoint Q (positiveOwners d)) (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  let id := sourceId p
  let t := faceTable (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)
  let ph := phaseTable id
  let b := base p t ph
  let c := weightAt p
  obtain ⟨source,more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨formed,more⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨windows,more⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨money,psd⟩ := Bool.and_eq_true_iff.mp more
  have actual : realRows (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id) t := (of_decide_eq_true source).2.2.1
  obtain ⟨T,caps⟩ := three_caps K hn dis tax
  obtain ⟨y,orig⟩ := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.feasible K T caps id same t ph (same.symm ▸ actual) windows hc hu
  obtain ⟨x,w,geo,ret⟩ := retained_placement K p formed paid
  let z := ext p (place K y) (realSite K x) w
  have all (i : Tags p) : Valid z r (family p b i) := by
    unfold family
    split
    next hi =>
      change Valid z r (liftCell (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id) t ph ⟨i.val,hi⟩))
      rw [←same]
      simpa only [Valid,liftCell,eval_lift,z,ext_embed] using orig ⟨i.val,hi⟩
    next => exact patch_valid K T caps p formed y (realSite K x) w geo (residual K T caps dis hc p x ret y w) _
  have floor : (floorCharge:ℝ)≤value z (lift embed objective) := by
    rw [eval_lift,show z∘embed=place K y from ext_embed _ _ _ _,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective_value K y]
    exact original_charge K
  exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.expense z hc.1 hu all money psd floor

theorem source_eq (p : Key) {i : Id} (h : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p=(i.val:ℤ)) : sourceId p=i := by
  unfold sourceId;rw [h];simp

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
