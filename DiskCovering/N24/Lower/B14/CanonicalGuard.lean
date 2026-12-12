module

public import DiskCovering.N24.Lower.B14.GuardTicketCover
public import DiskCovering.Exact.Root.BoundedCompositions
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CanonicalGuard
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.AnnularPacket
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

/-- The physical cut is common to all shell widths, every boundary switch and the ear. -/
abbrev Cut (C : CentralGeometry D) := Fin C.rim.size × Bool

def frame (hb : D.B=14) (c : Cut C) := makePlacement D C hb c.1 c.2

def digits (hb : D.B=14) (c : Cut C) : List ℕ :=
  List.ofFn fun i : Fin C.rim.size => DiskCovering.N24.Lower.B14.OwnerFan.span D C ((frame hb c).S i)

def address (hb : D.B=14) (c : Cut C) := Nat.ofDigits 4 (digits hb c)

private theorem decode_digit (w : List ℕ) (h : ∀ x∈w,x<4) (j : ℕ) (hj : j<w.length) :
    (Nat.ofDigits 4 w/4^j)%4=w[j] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j (by decide) w h,
    Nat.ofDigits_mod_eq_head!]
  have head : (w.drop j).head! = w[j] := by
    rw [List.drop_eq_getElem_cons hj]
    rfl
  rw [head]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem hj))

theorem digits_bound (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (c : Cut C) : ∀ x∈digits hb c,x<4 := by
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact Nat.lt_succ_of_le (span_le D hR hb C ha _)

theorem word_at (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (c : Cut C) {t : Ticket} (hs : t.size=C.rim.size) (hw : t.digits=address hb c) :
    t.word=digits hb c := by
  apply List.ext_getElem
  · simp [AnnularPacket.Ticket.word,digits,hs]
  · intro j hj ht
    simp only [AnnularPacket.Ticket.word,List.getElem_ofFn] at hj ⊢
    rw [hw]
    exact decode_digit (digits hb c) (digits_bound hR hb ha c) j ht

theorem chart_at (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (c : Cut C) {t : Ticket} (hs : t.size=C.rim.size) (hw : t.digits=address hb c)
    (he : t.ear=marker (frame hb c)) : Chart t (frame hb c) := by
  apply chart_from_numbers hb hR c.1 c.2 hs _ he
  intro j
  have word := word_at hR hb ha c hs hw
  have hj : j.val<t.word.length := by simp [AnnularPacket.Ticket.word,hs]
  unfold width
  rw [word,List.getD_eq_getElem?_getD]
  have bound : j.val < (digits hb c).length := by rw [←word]; exact hj
  rw [getElem?_pos (digits hb c) j.val bound,Option.getD_some]
  simp only [digits,List.getElem_ofFn]
  rfl

def chunk (t : Ticket) (s : ℕ) : Finset (Fin 14) :=
  (Finset.range (width t s+1)).image (indexAt t s)

theorem chunk_image {t : Ticket} {P : Placement D C} (chart : Chart t P) (s : Fin C.rim.size) :
    (chunk t s.val).image P.O = DiskCovering.N24.Lower.B14.NoAttachment.block D C (P.S s) := by
  ext v
  constructor
  · intro picked
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp picked
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hi
    have lim := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    rw [chart.vertex_eq s h lim]
    refine Finset.mem_image.mpr ⟨DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev (width t s.val) h,Finset.mem_range.mpr ?_,rfl⟩
    rw [←chart.width_eq s]
    cases P.rev <;> simp [DiskCovering.N24.Lower.B14.NoAttachment.orient]; omega
  · intro picked
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp picked
    have lim : h≤width t s.val := by simpa only [Nat.lt_succ_iff,chart.width_eq] using Finset.mem_range.mp hh
    let a := DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev (width t s.val) h
    have al : a≤width t s.val := by cases H : P.rev <;> simp [a,DiskCovering.N24.Lower.B14.NoAttachment.orient,H]; omega
    refine Finset.mem_image.mpr ⟨indexAt t s.val a,
      Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (Nat.lt_succ_of_le al),rfl⟩,?_⟩
    rw [chart.vertex_eq s a al]
    change vertex D C (P.S s) (DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev (width t s.val) a)=vertex D C (P.S s) h
    congr 1
    cases H : P.rev <;> simp [a,DiskCovering.N24.Lower.B14.NoAttachment.orient,H]; omega

/-- Any original face, including a triangle wholly inside the rim, can pay
for at most six distinct original owner blocks represented by its shell vertices. -/
theorem face_footprint (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    {P : Placement D C} {t : Ticket} (ch : Chart t P) (f : D.Face) (J : Finset (Fin C.rim.size))
    (onFace : ∀ j∈J,C.rim.vertex (P.S j)∈f.val) :
    (J.biUnion fun j => chunk t j.val).card≤6 := by
  let I := J.biUnion fun j => chunk t j.val
  have actual : DiskCovering.N24.Lower.B14.Footprint.OnFace D f (I.image P.O) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp hi
    have charged := DiskCovering.N24.Lower.B14.Footprint.paid_vertex D (onFace j hj) (block_in_disk D C hR hb ha (P.S j))
    apply charged
    rw [←chunk_image ch]
    exact Finset.mem_image_of_mem _ mem
  have bound := DiskCovering.N24.Lower.B14.Footprint.no_face_seven D hR hb actual
  simpa only [Finset.card_image_of_injective _ P.O.injective,I] using bound

def wideChunk {n : ℕ} (t : Ticket) (s : Fin n) :=
  chunk t s.val ∪ chunk t (finRotate n s).val

def wideSite (P : Placement D C) (s : Fin C.rim.size) :=
  if P.rev then P.S (finRotate C.rim.size s) else P.S s

theorem wide_image {t : Ticket} {P : Placement D C} (chart : Chart t P) (s : Fin C.rim.size) :
    (wideChunk t s).image P.O = DiskCovering.N24.Lower.B14.NoAttachment.wide D C (wideSite P s) := by
  rw [wideChunk,Finset.image_union,chunk_image chart,chunk_image chart]
  have next := P.shell_next s
  cases e : P.rev <;> simp [e] at next <;> simp [wideSite,e,DiskCovering.N24.Lower.B14.NoAttachment.wide,next,Finset.union_comm]

/-- The four finite restrictions used to enumerate guard necklaces hold in the
normalized coordinates, including cuts which reverse both cyclic orderings. -/
theorem restrictions (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    {t : Ticket} {P : Placement D C} (ch : Chart t P) :
    (∀ s : Fin C.rim.size,(wideChunk t s).card≤6) ∧
    (∀ s q : Fin C.rim.size,(chunk t s.val).card=4 → (chunk t q.val).card=4 →
      ¬Disjoint (chunk t s.val) (chunk t q.val)) ∧
    (∀ s q : Fin C.rim.size,(wideChunk t s).card=6 → (chunk t q.val).card=4 →
      ¬Disjoint (wideChunk t s) (chunk t q.val)) ∧
    (∀ s q : Fin C.rim.size,(wideChunk t s).card=6 → (wideChunk t q).card=6 →
      ¬Disjoint (wideChunk t s) (wideChunk t q)) := by
  obtain ⟨wide,ss,ws,ww⟩ := legal_footprints D C hR hb ha
  have a (s : Fin C.rim.size) : (DiskCovering.N24.Lower.B14.NoAttachment.block D C (P.S s)).card=(chunk t s.val).card := by
    rw [←chunk_image ch,Finset.card_image_of_injective _ P.O.injective]
  have b (s : Fin C.rim.size) : (DiskCovering.N24.Lower.B14.NoAttachment.wide D C (wideSite P s)).card=(wideChunk t s).card := by
    rw [←wide_image ch,Finset.card_image_of_injective _ P.O.injective]
  refine ⟨fun s => (b s) ▸ wide (wideSite P s),?_,?_,?_⟩
  · intro s q hs hq dis
    apply ss _ _ ((a s).trans hs) ((a q).trans hq)
    rw [←chunk_image ch,←chunk_image ch,Finset.disjoint_image P.O.injective]
    exact dis
  · intro s q hs hq dis
    apply ws _ _ ((b s).trans hs) ((a q).trans hq)
    rw [←wide_image ch,←chunk_image ch,Finset.disjoint_image P.O.injective]
    exact dis
  · intro s q hs hq dis
    apply ww _ _ ((b s).trans hs) ((b q).trans hq)
    rw [←wide_image ch,←wide_image ch,Finset.disjoint_image P.O.injective]
    exact dis

end
end DiskCovering.N24.Lower.B14.CanonicalGuard
