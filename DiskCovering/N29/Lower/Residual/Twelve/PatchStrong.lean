module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchCycle
public import DiskCovering.N29.Lower.Residual.Twelve.PatchPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open DiskCovering.N29.Lower.Residual.Receiver (prices)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical
noncomputable section

def strongBase (p : Key) (t : Vector Triple 26) (ph : Vector Phase 136) (e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags) : Cell :=
  if e.val=46 ∨ e.val=47 then {base p t ph e with radius := -(66/5)} else base p t ph e

def strongChecked (p : Key) : Bool :=
  let id := sourceId p
  let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
  let t := faceTable w
  let ph := phaseTable id
  let b := family p (strongBase p t ph)
  let c := weightAt p
  decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent p=(id.val:ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind id=5 ∧ (∀ i,w i≤2) ∧ realRows w t ∧
    (prices (patchIndex p)).size=271+lengthExtra p+2*(extraFaces p).length) &&
    (shape p && (phaseValid id ph && (numeric c b && pd (combined (lift embed objective) c b))))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem exclude_strong {p : Key} (ok : strongChecked p=true) (K : CanonicalAnnulus Y) (same : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p))
    (paid : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K p) (hn : n=29) (dis : Disjoint Q (positiveOwners d)) (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y)
    (aut : Autonomous d mark r A.labels Q) (M : CappedMinimum 29 n r d) (win : CountWindow d r)
    (full : Q=Finset.univ \ positiveOwners d) (attach : n<(positiveOwners d).card+Q.card+4)
    (hu : r≤(Root.cap:ℝ)) : False := by
  have hc := M.covering
  let id := sourceId p
  let t := faceTable (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)
  let ph := phaseTable id
  let b := strongBase p t ph
  let c := weightAt p
  obtain ⟨source,more⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨formed,more⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨windows,more⟩ := Bool.and_eq_true_iff.mp more
  obtain ⟨money,psd⟩ := Bool.and_eq_true_iff.mp more
  have actual : realRows (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id) t := (of_decide_eq_true source).2.2.2.1
  obtain ⟨T,caps⟩ := three_caps K hn dis tax
  obtain ⟨y,orig⟩ := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.feasible K T caps id same t ph (same.symm ▸ actual) windows hc hu
  obtain ⟨x,w,geo,ret⟩ := retained_placement K p formed paid
  let z := ext p (place K y) (realSite K x) w
  have all (i : Tags p) : Valid z r (family p b i) := by
    unfold family
    split
    next hi =>
      let k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags := ⟨i.val,hi⟩
      have flat : Valid (place K y) r (strongBase p t ph k) := by
        have Klo : (66/5:ℝ)*r^2≤shellPoly K := physical_floor K (same.symm ▸ (of_decide_eq_true source).2.2.1)
          caps.nonnegative.1 aut M win hu full attach
        have wk : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word (sourceId p)=K.w := same.symm
        unfold strongBase
        split
        next hit =>
          obtain ⟨_,core,fan⟩ := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.area_values K T y
          rcases hit with a|a
          · have eq : k=46 := Fin.ext a
            rw [eq]
            simp [base,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds,wk,Valid,value_weight,value_append,core,fan]
            linarith only [Klo,caps.nonnegative.2]
          · have eq : k=47 := Fin.ext a
            rw [eq]
            simp [base,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.bounds,Valid,value_weight,core]
            linarith only [Klo]
        next =>
          unfold base
          rw [wk]
          exact orig k
      simpa only [k,Valid,liftCell,eval_lift,z,ext_embed] using flat
    next => exact patch_valid K T caps p formed y (realSite K x) w geo (residual K T caps dis hc p x ret y w) _
  have floor : (floorCharge:ℝ)≤value z (lift embed objective) := by
    rw [eval_lift,show z∘embed=place K y from ext_embed _ _ _ _,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective_value K y]
    exact original_charge K
  exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.expense z hc.1 hu all money psd floor

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
