module

public import DiskCovering.N26.Lower.B16.K9.Prices.Model
public import DiskCovering.N26.Lower.B16.CorePaths.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Greedy.Residual.B16NineGreedy
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric
open Uniform.Residual.B16Uniform Exact.Certificate.CompactStream DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

structure Entry where
  word : List Nat
  needs : Nat
  price : CorePaths.Residual.B16CorePaths.Price

def net (w : List Nat) (c m : Nat) : Faces :=
  centralNet (wordPins w) c ++ Prices.Residual.B16NinePrices.capFaces w m

def Entry.checked (e : Entry) : Bool :=
  e.price.checked && present e.price.base.packet (net e.word e.needs 0)

/-- Only the named central triangles and the true one- or two-edge paths used
by the price are required of a filling. Unused source edges have no cost. -/
def Entry.supports (e : Entry) (c : Nat) : Bool :=
  (coreFaces e.needs).all (fun f => decide (f∈coreFaces c)) &&
    (List.finRange e.price.items.size).all (fun i => e.price.partOK (coreFaces c) e.price.items[i].2)

def readEntry : Reader Entry := fun c => do
  let (w,c) ← readList readNat c
  let (n,c) ← readNat c
  let (p,c) ← CorePaths.Residual.B16CorePaths.readPrice c
  return (⟨w,n,p⟩,c)

def entries (p : Payload) := (parse p (readList readEntry)).getD []
def checked (p : Payload) : Bool :=
  match parse p (readList readEntry) with | some es => es.all Entry.checked | none => false

theorem read_ok {p : Payload} (ok : checked p=true) {e : Entry} (mem : e∈entries p) : e.checked=true := by
  cases run : parse p (readList readEntry) with
  | none => simp [checked,run] at ok
  | some es =>
    have all : es.all Entry.checked=true := by simpa [checked,run] using ok
    exact List.all_eq_true.mp all _ (by simpa [entries,run] using mem)

private theorem beside_mono {fs gs : Faces} (inc : ∀f∈fs,f∈gs) {a b : Center}
    (h : CorePaths.Residual.B16CorePaths.beside fs a b=true) : CorePaths.Residual.B16CorePaths.beside gs a b=true := by
  obtain ⟨x,hx,edge⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨x,?_,edge⟩
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp_left (inc _))

private theorem part_mono (p : CorePaths.Residual.B16CorePaths.Price) {fs gs : Faces} (inc : ∀f∈fs,f∈gs)
    (t : CorePaths.Residual.B16CorePaths.Part) (ok : p.partOK fs t=true) : p.partOK gs t=true := by
  cases t with
  | basic _ => exact ok
  | circle => rfl
  | edge a b far =>
    rcases Bool.or_eq_true_iff.mp ok with direct|two
    · exact Bool.or_eq_true_iff.mpr (Or.inl (beside_mono inc direct))
    · obtain ⟨flag,yes⟩ := Bool.and_eq_true_iff.mp two
      obtain ⟨z,hz,steps⟩ := List.any_eq_true.mp yes
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp steps
      exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
        ⟨flag,List.any_eq_true.mpr ⟨z,hz,Bool.and_eq_true_iff.mpr ⟨beside_mono inc left,beside_mono inc right⟩⟩⟩))

theorem excluded {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {e : Entry} (ok : e.checked=true)
    {c m : Nat} (supports : e.supports c=true) (ring : present e.price.base.packet (net e.word e.needs m)=true)
    {fs : Faces} (T : RealizationOf D fs) (cap : R≤workingUpper)
    (actual : ∀f∈net e.word c m,f∈fs) : False := by
  obtain ⟨needs,roads⟩ := Bool.and_eq_true_iff.mp supports
  have core (f) (hf : f∈coreFaces c) : f∈fs :=
    actual f (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hf))))
  apply CorePaths.Residual.B16CorePaths.sound T e.price (Bool.and_eq_true_iff.mp ok).1 _ cap
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun f hf => ?_),List.all_eq_true.mpr (fun i hi =>
    part_mono e.price core _ (List.all_eq_true.mp roads i hi))⟩
  apply decide_eq_true
  have bound := of_decide_eq_true (List.all_eq_true.mp ring _ hf)
  rcases List.mem_append.mp bound with internal|outer
  · rcases List.mem_append.mp internal with rim|inner
    · exact actual f (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl rim))))
    · exact core f (of_decide_eq_true (List.all_eq_true.mp needs f inner))
  · exact actual f (List.mem_append.mpr (Or.inr outer))

theorem uncapped {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (none : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) (e : Entry) (ok : e.checked=true) (w : e.word=word D A hb cut) :
    e.supports (centralCode D A hb cut)≠true := by
  intro satisfied
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  apply excluded ok satisfied (Bool.and_eq_true_iff.mp ok).2 T cap
  intro f hf
  simp only [net,Prices.Residual.B16NinePrices.capFaces,w,pins_eq] at hf
  rcases List.mem_append.mp hf with hc|hf
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (ordinary_real D A hb full none cut f hf))))

end DiskCovering.N26.Lower.B16.K9.Greedy.Residual.B16NineGreedy
