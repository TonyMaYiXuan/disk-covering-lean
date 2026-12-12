module

public import DiskCovering.N24.Lower.B14.CentralWire

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralFootprint
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.CanonicalGuard DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi

def part (t : Ticket) (v : Fin 24) : Finset (Fin 14) :=
  if 14≤v.val ∧ v.val<14+t.size then DiskCovering.N24.Lower.B14.CanonicalGuard.chunk t (v.val-14) else ∅

def at24 (n : ℕ) : Fin 24 := ⟨n%24,Nat.mod_lt _ (by decide)⟩
def cost (t : Ticket) (code : ℕ) :=
  (part t (at24 (code/576)) ∪ part t (at24 (code/24)) ∪ part t (at24 code)).card

private theorem read_parts (a b c : Fin 24) :
    at24 (tripleCode a b c/576)=a ∧ at24 (tripleCode a b c/24)=b ∧ at24 (tripleCode a b c)=c := by
  have ai := a.isLt
  have bi := b.isLt
  have ci := c.isLt
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;> dsimp [at24,tripleCode] <;> omega

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

private theorem covered (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    {P : Placement D C} (L : Labels D C P.O P.S) {t : Ticket} (ch : Chart t P)
    (f : D.Face) (v : Fin 24) (vf : L.site v∈f.val) : DiskCovering.N24.Lower.B14.Footprint.OnFace D f ((part t v).image P.O) := by
  by_cases h : 14≤v.val ∧ v.val<14+t.size
  · let s : Fin C.rim.size := ⟨v.val-14,by have size := ch.size_eq; omega⟩
    have ident : shellId (C:=C) s=v := Fin.ext (by dsimp [shellId,s]; omega)
    have site : L.site (shellId s)=C.rim.vertex (P.S s) := L.shell_eq s
    rw [←ident,site] at vf
    have pay := DiskCovering.N24.Lower.B14.Footprint.paid_vertex D vf (block_in_disk D C hR hb ha (P.S s))
    simpa only [part,ite_eq_left h,←chunk_image ch] using pay
  · simp only [part,ite_eq_right h,Finset.image_empty]
    intro i hi; exact False.elim (Finset.notMem_empty i hi)

/-- The three vertices belong to the same original central triangle. Its
whole union of shell footprints, measured in the same cut, is bounded by six. -/
theorem cost_le (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    {P : Placement D C} (L : Labels D C P.O P.S) {t : Ticket} (ch : Chart t P)
    (x : ℕ) (mem : x∈source D C L) : cost t x≤6 := by
  obtain ⟨a,b,c,f,_,_,rfl,F⟩ := source_is_original D C L mem
  obtain ⟨ha',hb',hc'⟩ := read_parts a b c
  rw [cost,ha',hb',hc']
  have A := covered hR hb ha L ch f a (by rw [F]; simp)
  have B := covered hR hb ha L ch f b (by rw [F]; simp)
  have K := covered hR hb ha L ch f c (by rw [F]; simp)
  have full := DiskCovering.N24.Lower.B14.Footprint.join_face D (DiskCovering.N24.Lower.B14.Footprint.join_face D A B) K
  rw [←Finset.image_union,←Finset.image_union] at full
  simpa only [Finset.card_image_of_injective _ P.O.injective] using DiskCovering.N24.Lower.B14.Footprint.no_face_seven D hR hb full

end DiskCovering.N24.Lower.B14.CentralFootprint
