module

public import DiskCovering.N24.Lower.B14.AnnularPacket
public import DiskCovering.N24.Lower.B14.FanEars

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.Footprint DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N24.Lower.B14.AnnularPacket
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

theorem vertex_zero (s : Fin C.rim.size) : vertex D C s 0=guard D C (previous C.rim s) := rfl

theorem vertex_span (s : Fin C.rim.size) : vertex D C s (span D C s)=guard D C s := by
  apply Fin.ext
  dsimp only [vertex,DiskCovering.N24.Lower.B14.Footprint.run,DiskCovering.N24.Lower.B14.OwnerFan.span]
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  let a := guard D C (previous C.rim s)
  let b := guard D C s
  change (a.val+DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a b)%D.B=b.val
  dsimp only [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward]
  split_ifs with h
  · rw [show a.val+(b.val-a.val)=b.val by omega,Nat.mod_eq_of_lt b.isLt]
  · rw [show a.val+(D.B-a.val+b.val)=D.B+b.val by have:=a.isLt; omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt b.isLt]

def original {O S} (L : Labels D C O S) (a b c : Fin 24) :=
  ∃ f : VoronoiFace D.center,f.val={L.site a,L.site b,L.site c}

theorem code_in_source {O S} (L : Labels D C O S) {a b c : Fin 24} (F : original D C L a b c) :
    DiskCovering.N24.Lower.B14.AnnularPacket.code a.val b.val c.val∈source D C L := by
  obtain ⟨f,eq⟩ := F
  have card := f.card
  rw [eq] at card
  have ab : a≠b := by
    rintro rfl
    by_cases h : L.site a=L.site c <;> simp [h] at card
  have ac : a≠c := by
    rintro rfl
    simp [L.site.injective.ne ab,(L.site.injective.ne ab).symm] at card
  have bc : b≠c := by
    rintro rfl
    simp [L.site.injective.ne ab] at card
  have ident {x y z : Fin 24} (xy : x<y) (yz : y<z)
      (E : ({L.site a,L.site b,L.site c} : Finset (Fin D.m)) = {L.site x,L.site y,L.site z})
      (numeral : DiskCovering.N24.Lower.B14.AnnularPacket.code a.val b.val c.val=tripleCode x y z) :
      DiskCovering.N24.Lower.B14.AnnularPacket.code a.val b.val c.val∈source D C L := by
    rw [numeral]
    exact Finset.mem_image.mpr ⟨(x,y,z),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy,yz,f,eq.trans E⟩,rfl⟩
  have sep₁ : a.val≠b.val := fun e=>ab (Fin.ext e)
  have sep₂ : a.val≠c.val := fun e=>ac (Fin.ext e)
  have sep₃ : b.val≠c.val := fun e=>bc (Fin.ext e)
  rcases lt_or_gt_of_ne sep₁ with h|h
  · rcases lt_or_gt_of_ne sep₃ with k|k
    · apply ident (x:=a) (y:=b) (z:=c) h k rfl
      dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,tripleCode]; omega
    rcases lt_or_gt_of_ne sep₂ with l|l
    · apply ident (x:=a) (y:=c) (z:=b) l k (by ext j; simp; tauto)
      dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,tripleCode]; omega
    · apply ident (x:=c) (y:=a) (z:=b) l h (by ext j; simp; tauto)
      dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,tripleCode]; omega
  · rcases lt_or_gt_of_ne sep₂ with k|k
    · apply ident (x:=b) (y:=a) (z:=c) h k (by ext j; simp; tauto)
      dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,tripleCode]; omega
    rcases lt_or_gt_of_ne sep₃ with l|l
    · apply ident (x:=b) (y:=c) (z:=a) l k (by ext j; simp; tauto)
      dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,tripleCode]; omega
    · apply ident (x:=c) (y:=b) (z:=a) l h (by ext j; simp; tauto)
      dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,tripleCode]; omega

/-- A span of one physical edge has an ordinary SOO face unless one of
its endpoints is the center of the unique original owner ear. -/
theorem single_at (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (s : Fin C.rim.size) {l : ℕ} (hl : l<span D C s)
    (left : ¬∃ i,Ear D i ∧ D.boundary.next i=vertex D C s l)
    (right : ¬∃ i,Ear D i ∧ D.boundary.next i=vertex D C s (l+1)) :
    ActualStep D C s l (l+1) := by
  exact (exact_faces D C hR hb ha s hl).2 (fun e=>right ⟨_,e,(vertex_next D C s l).symm⟩)
    (fun i hi e=>left ⟨i,e,hi⟩)

/-- When the middle vertex is the original ear's center, both the SOO
back triangle and the forward OOO ear are present on the same cover. -/
theorem cap_at (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (s : Fin C.rim.size) {l : ℕ} (hl : l<span D C s)
    (marked : ∃ i,Ear D i ∧ D.boundary.next i=vertex D C s (l+1)) :
    ActualStep D C s l (l+2) ∧ ∃ f : VoronoiFace D.center,
      f.val={D.boundary.owner (vertex D C s l),D.boundary.owner (vertex D C s (l+1)),
        D.boundary.owner (vertex D C s (l+2))} := by
  obtain ⟨i,ear,n⟩ := marked
  rw [vertex_next] at n
  have eq := D.boundary.next_injective n
  subst i
  obtain ⟨_,step⟩ := (exact_faces D C hR hb ha s hl).1 ear
  obtain ⟨f,F⟩ := ear
  exact ⟨step,f,by simpa only [vertex_next] using F⟩

end
end DiskCovering.N24.Lower.B14.NoAttachment
