module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenOne
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
meta import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenOne
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Fin.NatCast

def native (m : Fin 664) : Fin 1038:=⟨m.val,by have :=m.isLt;omega⟩
def word (w : Whole.Eleven.ElevenWord.Code) : Code 11:=⟨w.step,w.ear⟩
def originalWord (w : Code 11) : Whole.Eleven.ElevenWord.Code:=⟨w.step,w.ear⟩
def slot (v : Vertex) : Fin 13:=(index v:Fin 13)
def typed (m : Fin 664) := (Whole.Eleven.ElevenGraph.triangles (Whole.Eleven.ElevenCatalog.base (native m))).image (Finset.image slot)
def core (m : Fin 664) := DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.triangles 13 (eleven m)
def fee (m : Fin 664) := let i:=find 11 (eleven m); (DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare i).val,DiskCovering.N30.Lower.B17.BareCollar.joint i)
def admissible (m : Fin 664) (w : Code 11) : Prop:=
  let deg:=Whole.Eleven.ElevenWord.degree (native m) (originalWord w)
  (∀i,4≤deg i) ∧ (∃j,deg j≤5) ∧
    ∀i j,deg i=4 → deg j=4 → (Whole.Eleven.ElevenCatalog.base (native m)).adj i j≠true
instance (m : Fin 664) (w : Code 11) : Decidable (admissible m w):=by unfold admissible;infer_instance

def coreArr : Array (List Leaves.K9.LeafNineTariff.Triangle) := Array.ofFn core

theorem coreArr_getD (m : Fin 664) : coreArr.getD m.val [] = core m := by
  unfold coreArr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]

def vtx13 (i : Fin 13) : Vertex :=
  if h : i.val < 11 then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 11, by omega⟩

private theorem vtx13_surj (v : Vertex) : ∃ i : Fin 13, vtx13 i = v := by
  cases v with
  | inl j => exact ⟨⟨j.val, by omega⟩, by simp [vtx13, j.isLt]⟩
  | inr d => exact ⟨⟨11 + d.val, by omega⟩, by simp [vtx13]⟩

def innerArr (m : Fin 664) : Array Nat :=
  Array.ofFn (fun i : Fin 13 => (Whole.Eleven.ElevenCatalog.base (native m)).inner (vtx13 i))

def adjEdges (m : Fin 664) : List (Fin 13 × Fin 13) :=
  (List.finRange 13).flatMap fun i =>
    (List.finRange 13).filterMap fun j =>
      if (Whole.Eleven.ElevenCatalog.base (native m)).adj (vtx13 i) (vtx13 j) then some (i, j) else none

def admissibleFast (inner : Array Nat) (edges : List (Fin 13 × Fin 13)) (wArr : Array Nat) : Bool :=
  let d : Array Nat := Array.ofFn (fun i : Fin 13 =>
    inner.getD i.val 0 + if i.val < 11 then wArr.getD i.val 0 else 0)
  d.all (fun v => decide (4 ≤ v)) &&
  d.any (fun v => decide (v ≤ 5)) &&
  edges.all (fun p => !(decide (d.getD p.1.val 0 = 4) && decide (d.getD p.2.val 0 = 4)))

theorem admissibleFast_eq (m : Fin 664) (w : Code 11) (hnone : w.ear = none) :
    admissibleFast (innerArr m) (adjEdges m) (Array.ofFn (fun j : Fin 11 => advance w j + 1)) =
    decide (admissible m w) := by
  set d : Array Nat := Array.ofFn (fun i : Fin 13 =>
    (innerArr m).getD i.val 0 +
      if i.val < 11 then (Array.ofFn (fun j : Fin 11 => advance w j + 1)).getD i.val 0 else 0)
  have hd : ∀ i : Fin 13, d.getD i.val 0 = Whole.Eleven.ElevenWord.degree (native m) (originalWord w) (vtx13 i) := fun i => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    unfold innerArr vtx13
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    by_cases h : i.val < 11
    · simp only [h, ↓reduceIte, ↓reduceDIte]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h, Option.getD_some]
      unfold Whole.Eleven.ElevenWord.degree Whole.Eleven.ElevenWord.widthAt Whole.Eleven.ElevenWord.fee originalWord Whole.Eleven.ElevenWord.advance advance
      simp only [hnone, Nat.sub_zero]
      omega
    · simp only [h, ↓reduceIte, ↓reduceDIte, Nat.add_zero]
      rfl
  have hd_elem : ∀ (i : Nat) (hi : i < d.size), d[i]'hi = Whole.Eleven.ElevenWord.degree (native m) (originalWord w) (vtx13 ⟨i, by simpa [d] using hi⟩) := fun i hi => by
    have hlt : i < 13 := by simpa [d] using hi
    have hget : d.getD i 0 = d[i]'hi := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    rw [← hget]
    exact hd ⟨i, hlt⟩
  have hmem_edges : ∀ p : Fin 13 × Fin 13, p ∈ adjEdges m ↔ (Whole.Eleven.ElevenCatalog.base (native m)).adj (vtx13 p.1) (vtx13 p.2) = true := fun ⟨i, j⟩ => by
    unfold adjEdges
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨i', j', hl, rfl, rfl⟩; exact hl
    · intro hl; exact ⟨i, j, hl, rfl, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold admissibleFast admissible
  change ((d.all (fun v => decide (4 ≤ v)) && d.any (fun v => decide (v ≤ 5))) &&
    (adjEdges m).all (fun p => !(decide (d.getD p.1.val 0 = 4) && decide (d.getD p.2.val 0 = 4)))) = true ↔ _
  simp only [Bool.and_eq_true, Array.all_eq_true, Array.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, ⟨idx, hidx, h2⟩⟩, h3⟩
    refine ⟨fun v => ?_, ⟨vtx13 ⟨idx, by simpa [d] using hidx⟩, ?_⟩, fun u v hu hv hadj => ?_⟩
    · obtain ⟨i, rfl⟩ := vtx13_surj v
      have hi : i.val < d.size := by simp [d]
      simpa [hd_elem i.val hi] using h1 i.val hi
    · simpa [hd_elem idx hidx] using h2
    · obtain ⟨i, rfl⟩ := vtx13_surj u
      obtain ⟨j, rfl⟩ := vtx13_surj v
      have hp := h3 (i, j) ((hmem_edges (i, j)).mpr hadj)
      rw [hd i, hd j] at hp
      rcases hp with hni | hnj
      · exact hni hu
      · exact hnj hv
  · rintro ⟨h1, ⟨v0, h2⟩, h3⟩
    obtain ⟨i0, rfl⟩ := vtx13_surj v0
    refine ⟨⟨fun idx hidx => ?_, ⟨i0.val, by simp [d], ?_⟩⟩, fun p hp => ?_⟩
    · rw [hd_elem idx hidx]; exact h1 (vtx13 ⟨idx, by simpa [d] using hidx⟩)
    · rw [hd_elem i0.val (by simp [d])]; exact h2
    · rw [hd p.1, hd p.2]
      have hadj := (hmem_edges p).mp hp
      by_cases h4 : Whole.Eleven.ElevenWord.degree (native m) (originalWord w) (vtx13 p.1) = 4
      · exact Or.inr fun h4' => h3 (vtx13 p.1) (vtx13 p.2) h4 h4' hadj
      · exact Or.inl h4

private theorem slots : ∀v : Vertex,(slot v).val=index v ∧ DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.decode (slot v)=v:=by native_decide

theorem raw (m : Fin 664) : (typed m).image (Finset.image Fin.val)=eleven m:=by
  rw [typed,Finset.image_image]
  apply Finset.image_congr
  intro t _
  rw [Function.comp_apply,Finset.image_image]
  exact Finset.image_congr (fun v _=>(slots v).1)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem shape (S : Classification.OriginalShape.Shape M P) (a : Fin P.size) : Classification.OriginalShape.Shape M (Whole.Eleven.ElevenCatalog.rebase P a):=by
  refine ⟨S.lower,S.small_owners,S.deep_pos,S.partition,S.total,S.faces,S.edges,?_⟩
  let t (j : Fin P.size):=DiskCovering.Geometry.Basic.SignedAngle.turn (Classification.PhysicalRim.carrier P j) (Classification.PhysicalRim.carrier P (finRotate P.size j))
  change (∑i,DiskCovering.Geometry.Basic.SignedAngle.turn (Classification.PhysicalRim.carrier P (Whole.Eleven.ElevenCatalog.offset P a i))
    (Classification.PhysicalRim.carrier P (Whole.Eleven.ElevenCatalog.offset P a (finRotate P.size i))))=1
  simp_rw [Whole.Eleven.ElevenCatalog.offset_next]
  exact (Equiv.sum_comp (Whole.Eleven.ElevenCatalog.offset P a) t).trans S.turn

theorem sync (p : Whole.Eleven.ElevenCatalog.Placement) (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w) :
    Synchronized M P hk (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p) whole (word w):=
  ⟨H.steps,
   fun i => by
     have hw := H.widths i
     cases hb' : p.back <;> cases he : w.ear <;>
       simpa [word, widthAt, advance, Rings.RingMesh.fee, Whole.Eleven.ElevenWord.widthAt, Whole.Eleven.ElevenWord.advance, Whole.Eleven.ElevenWord.fee, hb', he, receiver, Whole.Eleven.ElevenWord.receiver, DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion, Rings.RingMesh.Motion.site, Whole.Eleven.ElevenCatalog.Placement.site] using hw,
   H.total,H.flag,H.location⟩

include hm hb whole in
theorem number (p : Whole.Eleven.ElevenCatalog.Placement) (lim : p.model.val<664)
    (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p) :
    let m:Fin 664:=⟨p.model.val,lim⟩
    (typed m).image (Finset.image (Whole.Eleven.ElevenCatalog.name M P hk two p ∘ DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.decode))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D):=by
  dsimp only
  rw [typed,Finset.image_image,←Whole.Eleven.ElevenCatalog.true_complex M P hk two
    (Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole) p placed]
  apply Finset.image_congr
  intro f _
  rw [Function.comp_apply,Finset.image_image]
  exact Finset.image_congr (fun v _=>congrArg (Whole.Eleven.ElevenCatalog.name M P hk two p) (slots v).2)

include hm hb in
theorem source_low (p : Whole.Eleven.ElevenCatalog.Placement) (w : Whole.Eleven.ElevenWord.Code)
    (place : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w) (low : ∃v,Whole.Eleven.ElevenWord.degree p.model w v≤5) :
    ∃v∈Q D,(neighbors M.diagram.center v).card≤5:=by
  obtain ⟨v,l⟩:=low
  exact ⟨Whole.Eleven.ElevenCatalog.name M P hk two p v,Whole.Eleven.ElevenGraph.owned M P hk two (p.vertices v),
    (Whole.Eleven.ElevenWord.physical_degree M P hk two p whole hm hb place w H v) ▸ l⟩

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
