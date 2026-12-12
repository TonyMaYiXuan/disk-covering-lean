module

public import DiskCovering.N29.Lower.B18.ThreeQuartic
public import DiskCovering.N29.Lower.B18.PortExit
meta import DiskCovering.N29.Lower.B18.ThreeQuartic
meta import DiskCovering.N29.Lower.B18.PortExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Three
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.Energy Energy.Graph DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators

def weight (e : Fin 60) : ℚ := (rod.get e:ℚ)/den
def terminals (p : Fin 36) : Node×Node := (tip (ports.get p).1,tip (ports.get p).2)

theorem layout : ∀ e,edge.get e=edgesFor (labelFor 3) e := by native_decide
theorem gram_checked : Energy.Graph.BoundaryGramResponse.check (graph edge.get weight) (graph terminals g.get) factor=true := by
  native_decide
theorem prices :
    (∀ i,capRun (lastWeight weight i) price (caps.get i) ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) ∧
    fixedCost weight+(∑ i,caps.get i)-price*(3141592/1000000-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)<1452/1000 ∧
    0≤price ∧ ∀ e,0≤weight e := by native_decide

noncomputable section
theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (three : (starOnly (onBlock D.labels.1 Q) x y).card=3) (distinct : ∀ i,o i≠o (finRotate 9 i)) : False := by
  obtain ⟨j,s,faces,realPorts,_,_⟩ := original_layout 3 D L hu P inside (original_ports D L W hu P G)
    xy pair dd fans dds noEar three
  let o' := o ∘ perm j
  have inj := (owner_injective D L W hu P G distinct).comp (perm j).injective
  have owner' (i) : o' i∈positiveOwners d := P.2.2.1 _
  have nr (i) : o' i≠o' (finRotate 9 i) := inj.ne ((show ∀ i : Fin 9,i≠finRotate 9 i by native_decide) i)
  have dom (z : Node→Point) : weightedEnergy terminals (fun p => (g.get p:ℝ)) z≤
      weightedEnergy edge.get (fun e => (weight e:ℝ)) z := by
    simpa only [graph_cast,networkEnergy_edgeNetwork] using Energy.Graph.BoundaryGramResponse.check_sound _ _ _ gram_checked z
  obtain ⟨w,wind,pos,lim,upper⟩ := physical_bound (labelFor 3) edge.get weight ports.get g.get
    prices.2.2.2 layout dom D L hu s o' faces realPorts
  have top := budget_for weight price (1452/1000) caps.get prices.1 prices.2.1
    (fun i => prices.2.2.2 _) prices.2.2.1 d o' (fun i => owner_range L hu _ (owner' i))
    (owner_demand L hu hb o' owner' inj)
  obtain ⟨_,p,sum,_⟩ := simplex o' w wind lim
  have lo := angular (coordinate o' w) p sum
  rw [table.1] at upper
  have form (k : Fin 36) : (g.get k:ℝ)*sqDist (anchor (w (portData.get k).1)) (anchor (w (portData.get k).2)) =
      (power k:ℝ)*(1-Real.cos ((ceilingAngle k:ℝ)-surplus*share k (coordinate o' w))) := by
    rw [actual_chord o' w nr pos wind lim k]
    simp only [power,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    ring
  simp_rw [form] at upper
  norm_num at top
  linarith

def pricedCase {n : ℕ} (F : FaceSet n) (S : Finset (Fin n)) (x y : Fin n) (o : Fin 9→Fin n) : Prop :=
    (F.filter (fun f => f⊆S)).card=0 ∧ ((starOnly F x y).card=3 ∨ (starOnly F y x).card=3) ∧
    ∀ i,o i≠o (finRotate 9 i)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Three
