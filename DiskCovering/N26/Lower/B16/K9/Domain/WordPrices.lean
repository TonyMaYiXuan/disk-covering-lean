module

public import DiskCovering.N26.Lower.B16.K9.Domain.Geometry
public import DiskCovering.N26.Lower.B16.K9.Front.Angular

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring DiskCovering.N26.Lower.B16.K9.Residual.B16Nine Linked.Residual.B16NineLinked Linked.Blocks.Residual.B16NineLinked
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding Caps.Residual.B16Caps.Fans DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Minimality
open scoped Classical

def wide (w : List Nat) : Bool := (List.finRange 9).any fun i =>
  let u := Front.Residual.B16NineFront.sectors w i
  let v := Front.Residual.B16NineFront.sectors w (finRotate 9 i)
  (List.finRange 16).any fun a => (List.finRange 16).any fun b =>
    decide (a∈u ∧ ((b∈u ∧ long a b) ∨ (b∈v ∧ (Candidate.Response.relative a b).val=8)))

theorem not_wide {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    wide (word D A hb cut)≠true := by
  let G := recut A cut
  let w := word D A hb cut
  have eq (i : Shell) : starPins G s9 hb full i=Front.Residual.B16NineFront.sectors w i := by
    rw [all_pins D G hb s9 cap hm full i,actual_position A cut s9 hb,actual_width A cut s9 hb]
    rfl
  intro yes
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨a,_,hit⟩ := List.any_eq_true.mp hit
  obtain ⟨b,_,hit⟩ := List.any_eq_true.mp hit
  obtain ⟨ha,hb'⟩ := of_decide_eq_true hit
  let j := finRotate 9 i
  have near (k : Shell) (x : Anchor) (used : x∈Front.Residual.B16NineFront.sectors w k) :=
    starPin_near G s9 hb full k ((eq k).symm ▸ used)
  rcases hb' with ⟨ch,bad⟩|⟨ch,bad⟩
  · exact same_shell_cut_of_dist G s9 hb cap i a b (near i a ha) (near i b ch) bad
  · have different : i≠j := by
      intro e
      have h := congrArg Fin.val e
      simp only [j,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at h
      have := i.isLt
      omega
    have distinct : physicalSite G s9 i≠physicalSite G s9 j :=
      fun h => different ((finCongr s9.symm).injective (G.rim.vertex.injective h))
    have edge := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover (face G s9 i) distinct
      (shell_in G s9 i i (Or.inl rfl)) (shell_in G s9 i j (Or.inr rfl))
    exact two_shell_cut_of_dist G s9 hb cap i j a b (near i a ha) (near j b ch) edge bad

def wideAt (w : List Nat) (n : Nat) : Bool :=
  let i : Shell := ⟨n%9,by omega⟩
  let a : Anchor := ⟨n/9%16,by omega⟩
  let b : Anchor := ⟨n/144%16,by omega⟩
  let u := Front.Residual.B16NineFront.sectors w i
  let v := Front.Residual.B16NineFront.sectors w (finRotate 9 i)
  decide (a∈u ∧ ((b∈u ∧ long a b) ∨ (b∈v ∧ (Candidate.Response.relative a b).val=8)))

theorem wideAt_sound {w : List Nat} {n : Nat} (h : wideAt w n=true) : wide w=true :=
  List.any_eq_true.mpr ⟨⟨n%9,by omega⟩,List.mem_finRange _,
    List.any_eq_true.mpr ⟨⟨n/9%16,by omega⟩,List.mem_finRange _,
      List.any_eq_true.mpr ⟨⟨n/144%16,by omega⟩,List.mem_finRange _,h⟩⟩⟩

def foundWord (w : List Nat) (kind index : Nat) : Bool :=
  match kind with
  | 0 => Ring.Residual.B16Ring.rejected.toArray[index]? == some (wordPins w)
  | 1 => Spatial.Residual.B16Spatial.excluded.toArray[index]? == some (wordPins w)
  | 2 => wideAt w index
  | _ => false

theorem absent_word {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) (kind index : Nat) :
    foundWord (word D A hb cut) kind index≠true := by
  intro ok
  match kind with
  | 0 =>
    have eq := beq_iff_eq.mp ok
    have mem : wordPins (word D A hb cut)∈Ring.Residual.B16Ring.rejected := List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using eq)
    exact Ring.Residual.B16Ring.actual_word_excluded D A hb (by omega) cut cap ((pins_eq D A hb cut) ▸ mem)
  | 1 =>
    have eq := beq_iff_eq.mp ok
    have mem : wordPins (word D A hb cut)∈Spatial.Residual.B16Spatial.excluded := List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using eq)
    exact Spatial.Residual.B16Spatial.actual_excluded D A hb (by omega) cut cap ((pins_eq D A hb cut) ▸ mem)
  | 2 => exact not_wide D A hm hb cut s9 full cap (wideAt_sound ok)
  | _+3 => simp [foundWord] at ok

open Exact.Certificate.CompactStream Bare.Residual.B16Bare

def readWordRule : Reader Nat := readNat

def rules (p : Payload) := (parse p (readList readWordRule)).getD []

def validWord (w : List Nat) (q : Nat) := q==0 || foundWord w ((q-1)%3) ((q-1)/3)

def scanWords : List Name → List Nat → Bool
  | [],[] => true
  | e::es,q::qs => validWord e.2 q && scanWords es qs
  | _,_ => false

def nextWords : List Name → List Nat → List (List Nat)
  | e::es,q::qs => if q=0 then e.2::nextWords es qs else nextWords es qs
  | _,_ => []

theorem scan_paid {w : List Nat} (no : ∀k i,foundWord w k i≠true)
    {es : List Name} {qs : List Nat} {e : Name} (h : e∈es) (eq : w=e.2)
    (bound : scanWords es qs=true) : w∈nextWords es qs := by
  induction es generalizing qs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons v vs ih =>
    cases qs with
    | nil => simp [scanWords] at bound
    | cons q qs =>
      obtain ⟨vOK,rest⟩ := Bool.and_eq_true_iff.mp bound
      rcases List.mem_cons.mp h with hv|tail
      · rcases Bool.or_eq_true_iff.mp vOK with zero|hit
        · have z : q=0 := beq_iff_eq.mp zero
          simp [nextWords,z,eq,hv]
        · exact False.elim (no _ _ (by simpa only [eq,hv] using hit))
      · have mem := ih tail rest
        cases q <;> simp [nextWords,mem]

end DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
