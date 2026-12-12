module

public import DiskCovering.N29.Lower.B18.BlendFirstAngle
public import DiskCovering.N29.Lower.B18.BlendFirstPrice
meta import DiskCovering.N29.Lower.B18.BlendFirstAngle
meta import DiskCovering.N29.Lower.B18.BlendFirstPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors)
open Energy.Graph (weightedEnergy)
open Geometry.Basic (length vsmul)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.Energy Energy.Graph
open scoped BigOperators Classical

def terminals (p : Fin 36) : Node×Node := (tip (pairs.get p).1,tip (pairs.get p).2)
theorem layout : ∀ e,edge.get e=edgesFor (labelFor 4) e := by native_decide
theorem gram_checked : Energy.Graph.BoundaryGramResponse.check (graph edge.get wg) (graph terminals conductance.get) gram=true := by
  native_decide

noncomputable section

theorem physical_cut {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (nr : ∀ i,o i≠o (finRotate 9 i)) (w : Fin 9→Point) (z : Node→Point)
    (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) (outer_eq : ∀ i,z (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i))
    (range : ∀ i,radial (d (o i))-1≤radial (w i) ∧ radial (w i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (legs : ∀ e : Fin 60,sqDist (z (edgesFor (labelFor 4) e).1) (z (edgesFor (labelFor 4) e).2)≤rodCap d o e)
    (rad : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))) :
    coordinate o w 0<99/100 := by
  by_contra! h0
  let a := fun i => (realPart.get i:ℝ)
  let b := fun i => (imagPart.get i:ℝ)
  let u := fun i => displaced (a i) (b i) (w i)
  let z' := replaceTips z u
  have changed := change_legs d o (labelFor 4) w z a b hw outer_eq range legs
  have actual (e : Fin 60) : sqDist (z' (edge.get e).1) (z' (edge.get e).2)≤rodBill d o e := by
    rw [layout]
    exact changed e
  have gramBound : weightedEnergy terminals (fun p => (conductance.get p:ℝ)) z'≤
      weightedEnergy edge.get (fun e => (wg e:ℝ)) z' := by
    simpa only [graph_cast,networkEnergy_edgeNetwork] using Energy.Graph.BoundaryGramResponse.check_sound _ _ _ gram_checked z'
  have lower := energy_floor o w nr hw wind lim h0
  have spend : weightedEnergy edge.get (fun e => (wg e:ℝ)) z'≤∑ e : Fin 60,(wg e:ℝ)*rodBill d o e :=
    Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (actual e) (Rat.cast_nonneg.mpr (signs.2 e)))
  have st : (1435/1000:ℝ)<weightedEnergy terminals (fun p => (conductance.get p:ℝ)) z' := by
    simpa only [terminals,weightedEnergy,z',replace_tip,u,a,b] using lower
  have too := st.trans_le (gramBound.trans spend)
  linarith only [too,budget d o rad foot]

/-- Every physical no-ear 4/5 configuration with nine distinct supports
has a numbered exterior placement whose first simplex mass misses the
closed corner. Both original fan sectors, nine true ports and all 60
original rod bounds persist for subsequent price rows. -/
def Cuts {n : ℕ} (d : Fin n→Point) (F : FaceSet n) (S : Finset (Fin n))
    (v o : Fin 9→Fin n) (x y : Fin n) : Prop :=
  (F.filter (fun f => f⊆S)).card=0 → (starOnly F x y).card=4 →
  (∀ i,o i≠o (finRotate 9 i)) →
  ∃ (j : Fin 9) (w : Fin 9→Point) (z : Node→Point),
    let o' := o ∘ perm j
    sector v x j∈F ∧ sector v x (finRotate 9 j)∈F ∧ (∑ i,turn w i)=2*Real.pi ∧
    (∀ i,0<length (w i)) ∧ (∀ i,|turn w i|≤(capAt o' i:ℝ)) ∧
    (∀ i,z (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i)) ∧
    (∀ e : Fin 60,sqDist (z (edgesFor (labelFor 4) e).1) (z (edgesFor (labelFor 4) e).2)≤rodCap d o' e) ∧
    (∀ i,radial (d (o' i))-1≤radial (w i) ∧ radial (w i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)) ∧
    (∀ i,|turn w i|≤step (radial (d (o' i)))+step (radial (d (o' (finRotate 9 i))))) ∧
    coordinate o' w 0<99/100

theorem original_cut {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (deep : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2) :
    Cuts d (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v o x y := by
  intro noEar four distinct
  obtain ⟨j,s,faces,ports,first,second⟩ := original_layout 4 D L hu P inside (original_ports D L W hu P G)
    xy deep dd fans dds noEar four
  let o' := o ∘ perm j
  have inj := (owner_injective D L W hu P G distinct).comp (perm j).injective
  have owner (i) : o' i∈positiveOwners d := P.2.2.1 _
  have nr (i) : o' i≠o' (finRotate 9 i) := inj.ne ((show ∀ i : Fin 9,i≠finRotate 9 i by native_decide) i)
  obtain ⟨w,z,wind,hw,cap,_,legs,out,range,stepCap⟩ := physical_realization (labelFor 4) D L hu s o' faces ports
  exact ⟨j,w,z,first,second,wind,hw,cap,out,legs,range,stepCap,physical_cut d o' nr w z wind hw cap out range legs
    (fun i => owner_range L hu _ (owner i)) (owner_demand L hu hb o' owner inj)⟩

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First
