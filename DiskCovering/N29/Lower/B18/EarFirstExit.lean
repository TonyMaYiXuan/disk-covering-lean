module

public import DiskCovering.N29.Lower.B18.EarFirstData
public import DiskCovering.N29.Lower.B18.EarReflection
public import DiskCovering.N29.Lower.B18.ThreeQuartic
public import DiskCovering.N29.Lower.B18.PortExit
meta import DiskCovering.N29.Lower.B18.EarFirstData
meta import DiskCovering.N29.Lower.B18.EarReflection
meta import DiskCovering.N29.Lower.B18.ThreeQuartic
meta import DiskCovering.N29.Lower.B18.PortExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarFirst
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (length)
open Energy.Graph (weightedEnergy)
open DiskCovering.Energy Energy.Graph DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord
open scoped BigOperators Classical

def weight (e : Fin 60) : ℚ := (rod.get e:ℚ)/den
def terminals (p : Fin 36) : Node×Node := (tip (ports.get p).1,tip (ports.get p).2)
def power (p : Fin 36) : ℚ := 2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*g.get p
def bank : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank := ⟨surplusApprox/2,ceilingAngle,power,
  fun p => DiskCovering.N29.Lower.B18.Classification.Eighteen.Three.scalarLower.get (DiskCovering.N29.Lower.B18.Classification.Eighteen.Three.stepId p),kernel.get,14700000⟩

theorem tables : ports=portData ∧ DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks bank := by native_decide
theorem gram_checked : Energy.Graph.BoundaryGramResponse.check (graph edge.get weight) (graph terminals g.get) factor=true := by native_decide
theorem prices : (∀ i,capRun (lastWeight weight i) price (caps.get i) ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true) ∧
    fixedCost weight+(∑ i,caps.get i)-price*(3141592/1000000-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)<1441/1000 ∧
    0≤price ∧ ∀ e,0≤weight e := by native_decide

noncomputable section
abbrev localFaces := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.faces false
theorem layout : ∀ e,edge.get e=edgesFor localFaces e := by native_decide

def shift (j : Fin 9) (i : Fin 11) : Fin 11 := if i.val<9 then DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (slot j i.val) else i
theorem shifted : ∀ s j f k,shift j (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.faces s f k)=
    DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels {(if s then slot j 1 else j)} j 2 f k := by native_decide

theorem site_shift {n : ℕ} (v : Fin 9→Fin n) (x y : Fin n) (j : Fin 9) (i : Fin 11) :
    sites v x y j i=DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels v x y (shift j i) := by
  by_cases h : i.val<9
  · simp [sites,shift,h,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,(slot j i.val).isLt,perm]
  · simp [sites,shift,h,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.labels]

/-- The ear starts on either one of the two DSS faces of the short
reduced fan. The start is characterized using original DDS and DSS
incidences and original shell labels, in either cyclic rotation. -/
def startsHere {n : ℕ} (F : FaceSet n) (v : Fin 9→Fin n) (x y : Fin n) : Prop :=
  let B := earStarts F v
  B.card=1 ∧ ∀ j∈live B,({x,y,v j}:Finset (Fin n))∈F → coreFace B v j x∈F → B={j} ∨ B={slot j 1}

private theorem impossible {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    (o' : Fin 9→Fin n) (inj : Function.Injective o') (owner : ∀ i,o' i∈positiveOwners d)
    (w : Fin 9→Point) (z : Node→Point) (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o' i:ℝ)) (tips : ∀ i,z (tip i)=anchor (w i))
    (legs : ∀ e : Fin 60,sqDist (z (edgesFor localFaces e).1) (z (edgesFor localFaces e).2)≤rodCap d o' e) : False := by
  have nr (i) : o' i≠o' (finRotate 9 i) := inj.ne ((show ∀ i : Fin 9,i≠finRotate 9 i by native_decide) i)
  have dom : weightedEnergy terminals (fun p => (g.get p:ℝ)) z≤
      weightedEnergy edge.get (fun e => (weight e:ℝ)) z := by
    simpa only [graph_cast,networkEnergy_edgeNetwork] using Energy.Graph.BoundaryGramResponse.check_sound _ _ _ gram_checked z
  have actual (e : Fin 60) : sqDist (z (edge.get e).1) (z (edge.get e).2)≤rodCap d o' e := by rw [layout]; exact legs e
  have upper : (∑ p : Fin 36,(g.get p:ℝ)*sqDist (anchor (w (ports.get p).1)) (anchor (w (ports.get p).2))) ≤
      ∑ e : Fin 60,(weight e:ℝ)*rodCap d o' e := by
    calc
      _ = weightedEnergy terminals (fun p => (g.get p:ℝ)) z := by simp [weightedEnergy,terminals,tips]
      _ ≤ _ := dom.trans (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (actual e) (Rat.cast_nonneg.mpr (prices.2.2.2 e))))
  obtain ⟨_,pos,one,_⟩ := simplex o' w wind lim
  have close : |surplus-2*(bank.radius:ℝ)|≤(eps:ℝ) := by
    have id : 2*(bank.radius:ℝ)=(surplusApprox:ℝ) := by norm_num [bank,surplusApprox]
    rw [id]; exact approx
  have lower := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.angular bank tables.2 surplus close (coordinate o' w) pos one
  change ((14700000:ℤ):ℝ)/10000000≤∑ p : Fin 36,(power p:ℝ)*
    (1-Real.cos ((ceilingAngle p:ℝ)-surplus*share p (coordinate o' w))) at lower
  have top := budget_for weight price (1441/1000) caps.get prices.1 prices.2.1 (fun i => prices.2.2.2 _)
    prices.2.2.1 d o' (fun i => owner_range L hu _ (owner i)) (owner_demand L hu hb o' owner inj)
  rw [tables.1] at upper
  have form (p : Fin 36) : (g.get p:ℝ)*sqDist (anchor (w (portData.get p).1)) (anchor (w (portData.get p).2))=
      (power p:ℝ)*(1-Real.cos ((ceilingAngle p:ℝ)-surplus*share p (coordinate o' w))) := by
    rw [actual_chord o' w nr hw wind lim p]
    simp only [power,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    ring
  simp_rw [form] at upper
  norm_num at lower top
  linarith

theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a)
    (ears : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (ord : DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.Addressed (onBlock D.labels.1 Q) v x y) (fans : FanCounts D Q x y)
    (two : (starOnly (onBlock D.labels.1 Q) x y).card=2) (shape : startsHere (onBlock D.labels.1 Q) v x y)
    (distinct : ∀ i,o i≠o (finRotate 9 i)) : False := by
  obtain ⟨j,hj,originalFaces,_,dd,dss⟩ := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.placement D P ears ord fans
  have base := shape.2 j hj dd dss
  obtain ⟨s,hbase⟩ : ∃ s : Bool,earStarts (onBlock D.labels.1 Q) v={(if s then slot j 1 else j)} := by
    rcases base with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  rw [hbase,two] at originalFaces
  have localF (i) : Finset.univ.image (fun k => sites v x y j (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.faces s i k))∈D.labels.1 := by
    simpa only [site_shift,shifted] using originalFaces i
  let o' := o ∘ perm j
  have inj := (owner_injective D L W hu P G distinct).comp (perm j).injective
  have owner (i) : o' i∈positiveOwners d := P.2.2.1 _
  have realPorts : DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.PhysicalPorts d r (fun i => sites v x y j (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i)) o' := by
    simpa [sites,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,Function.comp_def,o'] using rotated (original_ports D L W hu P G) j
  obtain ⟨w,z,wind,hw,lim,tips,legs,_,_,_⟩ := physical_realization (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.faces s)
    D L hu _ o' localF realPorts
  cases s with
  | false => exact impossible L hu hb o' inj owner w z wind hw lim tips legs
  | true =>
    exact impossible L hu hb (o' ∘ DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.flip) (inj.comp DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.topology.1.1)
      (fun i => owner _) (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.point w) (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.nodes z) (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.winding w wind)
      (fun i => by simpa only [DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.point,DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.length_mirror] using hw (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.flip i))
      (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.limit o' w lim) (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.terminal w z tips) (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect.legs d o' z legs)

def pricedCase {n : ℕ} (F : FaceSet n) (v o : Fin 9→Fin n) (x y : Fin n) : Prop :=
  (∀ i,o i≠o (finRotate 9 i)) ∧
    ((starOnly F x y).card=2 ∧ startsHere F v x y ∨ (starOnly F y x).card=2 ∧ startsHere F v y x)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarFirst
