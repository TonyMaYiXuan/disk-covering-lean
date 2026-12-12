module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle04
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle04
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle01
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle01
public import DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank
meta import DiskCovering.N27.Lower.B17.PhaseClosure.B17ExitBank

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure Residual.PhaseClosure.ActualFiniteNetwork Residual.PhaseClosure.ProductNetwork Residual.PhaseClosure.ProductContext
open Residual.PhaseClosure.ProductCertificate Posterior.Product.PhaseClosure.B17ProductFinite DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

abbrev W := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.word
local instance : NeZero W.length := ⟨by decide⟩
abbrev E := Residual.PhaseClosure.FiniteExitBank.Entry 16
abbrev Pair := Fin 10 × Fin 10
abbrev Options := Fin W.length → Nat
abbrev G (i : Fin 2002) (q : Options) := graph hs (coresNine i) (outerFaces 17 W q)

def Closed (i : Fin 2002) : Prop := ∀ {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C),
  Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.fourth → P.word=W → DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.ActualCore P i → False

def Universal (i : Fin 2002) : Prop := ∀ q : Options, validOptions W q=true → Residual.PhaseClosure.FiniteDispatch.Excluded (G i q)

theorem close {i : Fin 2002} (paid : Universal i) : Closed i := by
  intro R C P h hw hi
  have hc : C.ownerCycle.count=17 := C.ownerCycle_count.trans h.1
  obtain ⟨q,valid,outer⟩ := actual_pure_outer P hc false (Or.inl rfl)
  let qs := castOptions hw q
  have good : validOptions W qs=true := (validOptions_cast hw q).trans valid
  have adj : ∀ a b,coresNine i a b=true ↔ VoronoiAdjacent C.centers
      (physical P false (innerLabel hs a)) (physical P false (innerLabel hs b)) := by
    intro a b
    have labels := (of_decide_eq_true core_label_checked).2.2.2
    simpa only [coresNine,Residual.PhaseClosure.B16FirstPhysicalFrame.physical,Function.comp_apply,labels,hc] using hi a b
  apply Residual.PhaseClosure.ActualFiniteDispatch.excludes P hc hs false (coresNine i) (outerFaces 17 W qs) adj
  · simpa only [qs,outerFaces_cast,hc] using outer
  · exact paid qs good

def mandatory : Nat := (ownerMask hs ||| facesMask (oiiFaces 17 W)) ||| facesMask (localFaces 17 W 0 0)

private theorem counts : ∀ j : Fin W.length, (Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize W j)).length=
    (if j.val=0 then 1 else 2) := by native_decide

theorem sufficient (e : E) {i : Fin 2002} {q : Options} {m : Nat}
    (le : subsetBits e.mask m=true)
    (inc : ∀ a b,Residual.PhaseClosure.GraphBitset.edge m a b=true → (G i q).edge a b=true) :
    Residual.PhaseClosure.FiniteDispatch.Excluded (G i q) := by
  intro R C hcount l actual outer reverse mapping realization
  refine Residual.PhaseClosure.FiniteDispatch.mono ?_ e.excluded C hcount actual outer reverse mapping realization
  refine ⟨funext (fun j => (ownerLabel_canonical hs j).symm),?_⟩
  intro a b h
  exact inc a b (subsetBits_edge le a b h)

theorem owner_and_outer {i : Fin 2002} {q : Options} (hq : validOptions W q=true) {a b : Fin 27}
    (e : Residual.PhaseClosure.GraphBitset.edge mandatory a b=true) : (G i q).edge a b=true := by
  have zero := (of_decide_eq_true hq) (0 : Fin W.length)
  have count0 : (Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize W (0 : Fin W.length))).length=1 := by decide
  rw [count0] at zero
  have q0 : q 0=0 := by omega
  apply (edge_outerFaces_iff hs (coresNine i) W q a b).mpr
  simp only [mandatory,Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true,Residual.PhaseClosure.GraphBitset.checkBinding_sound owner_seventeen_checked,
    facesMask_edge] at e
  rcases e with (h|h)|h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨0,by simpa only [q0] using h⟩))

def pairMask (xs : List Pair) := DiskCovering.Exact.Certificate.FiniteBitset.union (xs.map (fun p => atom (innerLabel hs p.1) (innerLabel hs p.2)))

def «matches» (i : Fin 2002) (xs : List Pair) := xs.all (fun e => coresNine i e.1 e.2 && coresNine i e.2 e.1)

/-- An already priced route may request only explicitly listed true central edges. -/
def validRoute (e : E) (xs : List Pair) := subsetBits e.mask (mandatory ||| pairMask xs)

theorem sparse {i : Fin 2002} (e : E) (xs : List Pair) (he : validRoute e xs=true)
    (hc : «matches» i xs=true) : Universal i := by
  intro q hq
  apply sufficient e he
  intro a b h
  rw [Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact owner_and_outer hq h
  · obtain ⟨m,hm,edge⟩ := (Residual.PhaseClosure.GraphBitset.edge_union _ _ _).mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have ep := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc p hp)
    have inc := (atom_edge _ _ a b).mp edge
    apply (edge_outerFaces_iff hs (coresNine i) W q a b).mpr
    right; left
    rcases inc.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [coreEdge_inner] using ep.1
    · simpa only [coreEdge_inner] using ep.2

def mode (b : Fin 256) (j : Fin W.length) : Nat := if j.val=0 then 0 else (b.val/2^(j.val-1))%2

private theorem mode_complete (q : Options) (hq : validOptions W q=true) : ∃ b : Fin 256,q=mode b := by
  have bound (j : Fin W.length) : q j < (if j.val=0 then 1 else 2) := by
    rw [← counts j]
    exact of_decide_eq_true hq j
  have h0 : q 0 < 1 := bound 0
  have h1 : q 1 < 2 := bound 1
  have h2 : q 2 < 2 := bound 2
  have h3 : q 3 < 2 := bound 3
  have h4 : q 4 < 2 := bound 4
  have h5 : q 5 < 2 := bound 5
  have h6 : q 6 < 2 := bound 6
  have h7 : q 7 < 2 := bound 7
  have h8 : q 8 < 2 := bound 8
  let n := 1*q 1+2*q 2+4*q 3+8*q 4+16*q 5+32*q 6+64*q 7+128*q 8
  have lt : n<256 := by dsimp only [n]; omega
  refine ⟨⟨n,lt⟩,?_⟩
  funext j
  change Fin 9 at j
  fin_cases j
  · change q 0 = 0
    omega
  · change q 1 = (n / 1) % 2
    dsimp only [n]
    omega
  · change q 2 = (n / 2) % 2
    dsimp only [n]
    omega
  · change q 3 = (n / 4) % 2
    dsimp only [n]
    omega
  · change q 4 = (n / 8) % 2
    dsimp only [n]
    omega
  · change q 5 = (n / 16) % 2
    dsimp only [n]
    omega
  · change q 6 = (n / 32) % 2
    dsimp only [n]
    omega
  · change q 7 = (n / 64) % 2
    dsimp only [n]
    omega
  · change q 8 = (n / 128) % 2
    dsimp only [n]
    omega

def whole : Fin 2002 := 2001
def wheelEdges := facesMask (centralFaces hs (coresNine whole))
def wheelMask (b : Fin 256) := (ownerMask hs ||| facesMask (outerFaces 17 W (mode b))) ||| wheelEdges

theorem rim (b : Fin 256) (e : E) (ok : subsetBits e.mask (wheelMask b)=true) :
    Residual.PhaseClosure.FiniteDispatch.Excluded (G whole (mode b)) := by
  apply sufficient e ok
  intro a c h
  simpa only [wheelMask,Residual.PhaseClosure.GraphBitset.edge_or,Residual.PhaseClosure.GraphBitset.checkBinding_sound owner_seventeen_checked,
    facesMask_edge,wheelEdges,coreCheck_sound hs coresNine core_nine_checked,G,graph] using h

abbrev Modes := {ls : List (Fin 256) // ∀b∈ls,Residual.PhaseClosure.FiniteDispatch.Excluded (G whole (mode b))}
theorem wheel (ls : Modes) (all : ls.val=List.finRange 256) : Universal whole := by
  intro q hq
  obtain ⟨b,rfl⟩ := mode_complete q hq
  exact ls.property b (all.symm ▸ List.mem_finRange b)

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced
