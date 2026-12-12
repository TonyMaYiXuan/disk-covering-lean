module

public import DiskCovering.N25.Lower.B16.Wheel.Shapes
public import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Actual
meta import DiskCovering.N25.Lower.B16.Wheel.Shapes
meta import DiskCovering.N25.Lower.B16.Wheel.Dispatch.Actual

@[expose] public section

/-! Terminal diagrams read their sector fan choices from the same header
as their checked harmonic energy. A failed guard or an unused digit
cannot select a geometric witness. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Refined

open DiskCovering.N25.Lower.B16.Wheel.Frame DiskCovering.N25.Lower.B16.Wheel.Shapes DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open B15.K9.Exterior.NineExterior
open scoped Classical

def chosen (width code : Nat) : Nat :=
  if width=2 then #[1,0].getD code 8 else #[4,1,2,3,0].getD code 8

def requests (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (flat : Bool) : List (Fin 8 × Nat) :=
  if flat then (List.finRange 8).map fun i => (i,if h.ears.contains i.val then 1 else 0)
  else h.choices.toList.map fun (p : Nat × Nat) =>
    let i : Fin 8 := ⟨p.1%8,by omega⟩
    (i,chosen (word h i) p.2)

def Compatible (s : Shape) (items : List (Fin 8 × Nat)) : Prop := ∀ p∈items,s p.1=p.2

def licensed (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (flat : Bool) (f : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple) : Bool :=
  let w := word h
  sparseFace w f || (requests h flat).any (fun p =>
    decide (w p.1=2 ∨ w p.1=3) && (List.range (w p.1)).any (fun j =>
      decide (DiskCovering.N25.Lower.B16.Wheel.Energy.members f=DiskCovering.N25.Lower.B16.Wheel.Energy.members (face w p.1 p.2 j))))

def headerCheck (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (flat : Bool) : Bool := h.faces.all (licensed h flat)

def refinedSource (i : Fin 46) : Fin 600 := ⟨541+i.val,by have := i.isLt; omega⟩

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB) (m : CyclicMap 8)

theorem occurs (T : CatalogPlacement C hB) (wheel : T.row=21) (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (flat : Bool)
    (s : Shape) (real : Realizes C hB A m s) (equal : word h=step m A.steps)
    (aligned : Compatible s (requests h flat)) (allowed : headerCheck h flat=true) :
    DiskCovering.N25.Lower.B16.Wheel.Energy.FaceOccurs C hB h (phase C hB A m) (core m) := by
  intro f
  have used : licensed h flat h.faces[f]=true := Array.all_eq_true.mp allowed f.val f.isLt
  rcases Bool.or_eq_true_iff.mp used with sparse | sector
  · apply DiskCovering.N25.Lower.B16.Wheel.Frame.single C hB A m T wheel
    rwa [←equal]
  · obtain ⟨p,hp,test⟩ := List.any_eq_true.mp sector
    obtain ⟨size,found⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨j,hj,bind⟩ := List.any_eq_true.mp found
    have sz : word h p.1=2 ∨ word h p.1=3 := of_decide_eq_true size
    have id : DiskCovering.N25.Lower.B16.Wheel.Energy.members h.faces[f]=DiskCovering.N25.Lower.B16.Wheel.Energy.members (face (word h) p.1 p.2 j) := of_decide_eq_true bind
    have bound := List.mem_range.mp hj
    rw [equal] at sz bound id
    rw [id,←aligned p hp]
    exact real.2 p.1 sz j bound

theorem headers : Finset.univ.checkAll (fun i : Fin 46 =>
    headerCheck (EnergyBlocks.Energy.source (refinedSource i)) false)=true := by native_decide

def «matches» (w : Word) (s : Shape) (i : Fin 46) : Bool :=
  let h := EnergyBlocks.Energy.source (refinedSource i)
  Finset.univ.checkAll (fun j : Fin 8 => decide (word h j=w j)) &&
    (requests h false).all (fun p => decide (s p.1=p.2))

def choices (w : Word) : List (Fin 8) → List (List Nat)
  | [] => [[]]
  | j::js => (List.range (limit (w j))).flatMap fun k => (choices w js).map (List.cons k)

def covers (wordId : Fin 5) : Bool :=
  let w := DiskCovering.N25.Lower.B16.Wheel.Dispatch.hard wordId.castSucc
  (choices w (List.finRange 8)).all fun a => Finset.univ.checkAny («matches» w (fun j => a.getD j.val 0))

theorem covered : Finset.univ.checkAll covers=true := by native_decide

private theorem listed {w : Word} {s : Shape} (bounded : ∀i,s i<limit (w i)) (js : List (Fin 8)) :
    js.map s∈choices w js := by
  induction js with
  | nil => simp [choices]
  | cons j js ih =>
    exact List.mem_flatMap.mpr ⟨s j,List.mem_range.mpr (bounded j),
      List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem reject (T : CatalogPlacement C hB) (wheel : T.row=21) (q : Fin 5)
    (raw : DiskCovering.N25.Lower.B16.Wheel.Dispatch.hard q.castSucc=step m A.steps) : False := by
  obtain ⟨s,real,_⟩ := measured C hB A m T
  let w := DiskCovering.N25.Lower.B16.Wheel.Dispatch.hard q.castSucc
  have bnd (i : Fin 8) : s i<limit (w i) := by rw [show w=step m A.steps from raw]; exact real.1 _
  let v := (List.finRange 8).map s
  have project (j : Fin 8) : v.getD j.val 0=s j := by
    fin_cases j <;> rfl
  have cov := (Finset.checkAll_eq_true _ _).mp covered q (Finset.mem_univ _)
  have selected := List.all_eq_true.mp cov v (listed bnd _)
  obtain ⟨i,_,good⟩ := (Finset.checkAny_eq_true _ _).mp selected
  obtain ⟨words,keys⟩ := Bool.and_eq_true_iff.mp good
  let h := EnergyBlocks.Energy.source (refinedSource i)
  have eqn : word h=w := by
    funext j
    exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp words j (Finset.mem_univ _))
  have compatible : Compatible s (requests h false) := by
    intro p hp
    have checked := of_decide_eq_true (List.all_eq_true.mp keys p hp)
    simpa only [project] using checked
  exact rejected C hB (refinedSource i) (phase C hB A m) (core m)
    (occurs C hB A m T wheel h false s real (eqn.trans raw) compatible
      ((Finset.checkAll_eq_true _ _).mp headers i (Finset.mem_univ _)))

end DiskCovering.N25.Lower.B16.Wheel.Refined
