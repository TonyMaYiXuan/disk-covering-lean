module

public import DiskCovering.N29.Lower.B18.EarLookup
public import DiskCovering.N29.Lower.B18.PortOriginal
public import Mathlib.Data.List.GetD
meta import DiskCovering.N29.Lower.B18.EarLookup
meta import DiskCovering.N29.Lower.B18.PortOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators

def triples (B : Finset (Fin 9)) (j : Fin 9) (k : ℕ) : List (Fin 3→Fin 11) :=
  let pos := fun h => advance B j h
  ((base B j).map (fun h => ![DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (pos h),DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (slot (pos h) 1),DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (slot (pos h) 2)])) ++
  ((List.range (live B).card).map (fun h => ![DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (pos h),DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (coreNext B (pos h)),if h<k then 9 else 10])) ++
  [![9,10,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell j],![9,10,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell (pos k)]]

def physicalLabels (B : Finset (Fin 9)) (j : Fin 9) (k : ℕ) (f : Fin 11) : Fin 3→Fin 11 :=
  (triples B j k).getD f.val (fun _ => 0)

private def coordinateCheck (B : Finset (Fin 9)) : Bool :=
  !decide (∀ i ∈ B, slot i 1 ∉ B) ||
    (List.finRange 9).all fun j =>
      !decide (j ∈ live B) ||
        (List.finRange 10).all fun k =>
          !decide (k.val ≤ (live B).card) ||
            (decide ((triples B j k.val).length = 11) &&
              (List.finRange 9).all fun h =>
                !decide (h.val < (live B).card) ||
                  decide (advance B j h.val ∈ live B ∧
                    (advance B j h.val ∈ coreArc B j k.val ↔ h.val < k.val)))

private theorem coordinateCheck_true : ∀ B : Finset (Fin 9), coordinateCheck B = true := by
  native_decide

private theorem coordinates : ∀ B : Finset (Fin 9),(∀ i∈B,slot i 1∉B) →
    ∀ j∈live B,∀ k : Fin 10,k.val≤(live B).card →
      (triples B j k.val).length=11 ∧
      ∀ h : Fin 9,h.val<(live B).card →
        advance B j h.val∈live B ∧ (advance B j h.val∈coreArc B j k.val ↔ h.val<k.val) := by
  intro B sep j liveAt k fits
  have b := coordinateCheck_true B
  simp only [coordinateCheck, decide_eq_true sep, Bool.not_true, Bool.false_or] at b
  have c := List.all_eq_true.mp b j (List.mem_finRange j)
  simp only [decide_eq_true liveAt, Bool.not_true, Bool.false_or] at c
  have d := List.all_eq_true.mp c k (List.mem_finRange k)
  simp only [decide_eq_true fits, Bool.not_true, Bool.false_or, Bool.and_eq_true] at d
  refine ⟨of_decide_eq_true d.1, ?_⟩
  intro h actual
  have e := List.all_eq_true.mp d.2 h (List.mem_finRange h)
  simpa only [decide_eq_true actual, Bool.not_true, Bool.false_or, decide_eq_true_eq] using e

open scoped Classical
noncomputable section

def labels {n : ℕ} (v : Fin 9→Fin n) (x y : Fin n) (s : Fin 11) : Fin n :=
  if h : s.val<9 then v ⟨s.val,h⟩ else if s=9 then x else y

private theorem image_three {α : Type*} [DecidableEq α] (u : Fin 3→α) :
    Finset.univ.image u={u 0,u 1,u 2} := by
  have all : (Finset.univ:Finset (Fin 3))={0,1,2} := by decide
  simp [all]

/-- The order used for the 33 central rods is the original source order:
all ear faces, all reduced DSS faces, then the two original DDS faces. -/
theorem placement {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (_P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (order : Addressed (onBlock D.labels.1 Q) v x y)
    (fans : FanCounts D Q x y) :
    let B := earStarts (onBlock D.labels.1 Q) v
    let k := (starOnly (onBlock D.labels.1 Q) x y).card
    ∃ j∈live B,(∀ f : Fin 11,Finset.univ.image (fun a => labels v x y (physicalLabels B j k f a))∈D.labels.1) ∧
      (0<B.card → 2*k≤(live B).card → 1<B.card ∨ k=2 → accepts B j k=true) ∧
      ({x,y,v j}:Finset (Fin n))∈onBlock D.labels.1 Q ∧ coreFace B v j x∈onBlock D.labels.1 Q := by
  let F := onBlock D.labels.1 Q
  let B := earStarts F v
  let k := (starOnly F x y).card
  obtain ⟨j,hj,sectors,dd₁,dd₂,source⟩ := order
  have kpos : 0<k := lt_of_lt_of_le (by decide : 0<2) fans.1
  obtain ⟨_,_,_,_,total⟩ := fans
  have liveSize := (finite_pairs B ear.2.1).1
  rw [←ear.2.2.1] at total
  change k+_+B.card=9 at total
  have k9 : k<10 := by omega
  have lim : k≤(live B).card := by omega
  obtain ⟨size,positions⟩ := coordinates B ear.2.1 j hj ⟨k,k9⟩ lim
  have liveBound : (live B).card≤9 := by omega
  have lab (i : Fin 9) : labels v x y (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i)=v i := by simp [labels,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell,i.isLt]
  have dx : labels v x y 9=x := by simp [labels]
  have dy : labels v x y 10=y := by simp [labels]
  have start : j∈coreArc B j k := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr kpos,rfl⟩
  have atStart := sectors j hj
  change coreFace B v j (if j ∈ coreArc B j k then x else y) ∈ F at atStart
  rw [ite_eq_left start] at atStart
  refine ⟨j,hj,?_,source,dd₁,atStart⟩
  intro f
  have idx : f.val<(triples B j k).length := by rw [size]; exact f.isLt
  have mem : physicalLabels B j k f∈triples B j k := by
    rw [physicalLabels,List.getD_eq_getElem _ _ idx]; exact List.getElem_mem idx
  have all (a : Fin 3→Fin 11) (ha : a∈triples B j k) :
      Finset.univ.image (fun t => labels v x y (a t))∈F := by
    rw [image_three]
    simp only [triples,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at ha
    rcases ha with ⟨h,hit,rfl⟩|⟨h,hit,rfl⟩|rfl|rfl
    · have b : advance B j h∈B := of_decide_eq_true (List.mem_filter.mp hit).2
      simpa [twoStepFace,lab] using (Finset.mem_filter.mp b).2
    · have hb := List.mem_range.mp hit
      obtain ⟨hv,ha⟩ := positions ⟨h,by omega⟩ hb
      have yes := sectors (advance B j h) hv
      change coreFace B v (advance B j h)
        (if advance B j h ∈ coreArc B j k then x else y) ∈ F at yes
      by_cases low : h<k
      · rw [ite_eq_left (ha.mpr low)] at yes
        simpa [coreFace,lab,dx,low] using yes
      · rw [ite_eq_right (mt ha.mp low)] at yes
        simpa [coreFace,lab,dy,low] using yes
    · simpa [lab,dx,dy] using dd₁
    · simpa [lab,dx,dy] using dd₂
  exact (Finset.mem_filter.mp (all _ mem)).1

/-- One original placement simultaneously serves every price and harmonic
response on this central graph, including later weighted combinations. -/
def SamePlacement {n : ℕ} (d : Fin n→Point) (F : FaceSet n) (v o : Fin 9→Fin n) (x y : Fin n) : Prop :=
  let B := earStarts F v
  let k := (starOnly F x y).card
  ∃ j∈live B,(0<B.card → 2*k≤(live B).card → 1<B.card ∨ k=2 → accepts B j k=true) ∧
    ∃ (w : Fin 9→Point) (z : Node→Point),(∑ i,turn w i)=2*Real.pi ∧ (∀ i,0<length (w i)) ∧
      (∀ i,|turn w i|≤(capAt o i:ℝ)) ∧ (∀ i,z (tip i)=anchor (w i)) ∧
      ∀ e : Fin 60,sqDist (z (edgesFor (physicalLabels B j k) e).1) (z (edgesFor (physicalLabels B j k) e).2)≤rodCap d o e

theorem original_network {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (ear : EarPositions (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (order : Addressed (onBlock D.labels.1 Q) v x y)
    (fans : FanCounts D Q x y) (ports : PhysicalPorts d r v o) :
    SamePlacement d (onBlock D.labels.1 Q) v o x y := by
  obtain ⟨j,hj,faces,source,_,_⟩ := placement D P ear order fans
  have physical : PhysicalPorts d r (fun i => labels v x y (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell i)) o := by
    simpa [labels,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.shell] using ports
  obtain ⟨w,z,wind,far,cap,tips,raw,_,_,_⟩ := physical_realization _ D L hu _ o faces physical
  exact ⟨j,hj,source,w,z,wind,far,cap,tips,raw⟩

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup
