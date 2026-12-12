module

public import DiskCovering.N24.Lower.B14.EncodedFace
public import DiskCovering.N24.Lower.B14.Annular

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.Footprint DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.N24.Lower.B14.PlacedStress
open scoped Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

def ownerIndex (i : ℕ) : Fin 14 := ⟨i%14,Nat.mod_lt _ (by decide)⟩
def shellId (s : Fin C.rim.size) : Fin 24 := ⟨14+s.val,by have:=s.isLt; have:=C.upper; omega⟩
def startAt (t : Ticket) (s : ℕ) := (t.word.take s).sum
def width (t : Ticket) (s : ℕ) := t.word.getD s 0
def indexAt (t : Ticket) (s h : ℕ) := ownerIndex (startAt t s+h)
def orient (r : Bool) (w h : ℕ) := if r then w-h else h

/-- Integer chart of one physical attachment-free annulus. Its fields
only reference the original two cyclic labelings, the guard steps, and
the position of the unique original ear. -/
structure Chart (t : Ticket) (P : Placement D C) : Prop where
  size_eq : t.size=C.rim.size
  width_eq : ∀ s : Fin C.rim.size,width t s.val=span D C (P.S s)
  vertex_eq : ∀ (s : Fin C.rim.size) (h : ℕ),h≤width t s.val →
    P.O (indexAt t s.val h)=vertex D C (P.S s) (orient P.rev (width t s.val) h)
  mark_eq : ∀ b : Fin 14,t.ear=b.val+1 ↔ ∃ i,Ear D i ∧ D.boundary.next i=P.O b

private theorem prev_num (s : Fin C.rim.size) :
    (previous C.rim s).val=(s.val+C.rim.size-1)%C.rim.size := by
  let n := C.rim.size
  have hi : s.val<n := s.isLt
  have hp : (previous C.rim s).val<n := (previous C.rim s).isLt
  have eq := congrArg Fin.val (next_previous C.rim s)
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at eq
  change ((previous C.rim s).val+1)%n=s.val at eq
  by_cases h : (previous C.rim s).val+1<n
  · rw [Nat.mod_eq_of_lt h] at eq
    change _=(s.val+n-1)%n
    rw [show s.val+n-1=n+(previous C.rim s).val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hp]
  · have eq' : (previous C.rim s).val+1=n := by omega
    rw [eq',Nat.mod_self] at eq
    change _=(s.val+n-1)%n
    rw [←eq,Nat.zero_add,Nat.mod_eq_of_lt (by omega : n-1<n)]
    omega

private theorem rim_code {t : Ticket} {P : Placement D C} (ch : Chart t P)
    (L : Labels D C P.O P.S) (s : Fin C.rim.size) :
    DiskCovering.N24.Lower.B14.AnnularPacket.code ((startAt t s.val)%14) (14+(s.val+t.size-1)%t.size) (14+s.val)∈source D C L := by
  let q := previous C.rim s
  have a := ch.vertex_eq s 0 (Nat.zero_le _)
  have n := P.shell_next q
  rw [show finRotate C.rim.size q=s from next_previous C.rim s] at n
  rw [ch.size_eq,←prev_num]
  apply code_in_source D C L (a:=ownerId (indexAt t s.val 0)) (b:=shellId q) (c:=shellId s)
  change ∃ f : VoronoiFace D.center, f.val={L.site (ownerId (indexAt t s.val 0)),L.site (shellId q),L.site (shellId s)}
  have own : L.site (ownerId (indexAt t s.val 0)) = D.boundary.owner (P.O (indexAt t s.val 0)) := L.owner_eq _
  have prev : L.site (shellId q) = C.rim.vertex (P.S q) := L.shell_eq q
  have next : L.site (shellId s) = C.rim.vertex (P.S s) := L.shell_eq s
  rw [own,prev,next,a]
  cases hr : P.rev
  · simp only [hr,Bool.false_eq_true,ite_false] at n
    have pre : P.S q=previous C.rim (P.S s) :=
      (finRotate C.rim.size).injective (n.trans (next_previous _ _).symm)
    refine ⟨C.rim.outsideFace (P.S q),?_⟩
    rw [C.rim.outside_vertices,n]
    simp only [orient,Bool.false_eq_true,ite_false,vertex_zero,←pre,guard_label]
    ext x; simp; tauto
  · simp only [hr,ite_true] at n
    refine ⟨C.rim.outsideFace (P.S s),?_⟩
    rw [C.rim.outside_vertices,n]
    simp only [orient,ite_true,Nat.sub_zero,ch.width_eq,vertex_span,guard_label]
    ext x; simp; tauto

private abbrev strip (t : Ticket) (s h : ℕ) := t.stripFaces s h

private theorem strip_source {t : Ticket} {P : Placement D C} (ch : Chart t P)
    (L : Labels D C P.O P.S) (hR : R≤comparisonRadius) (hb : D.B=14)
    (ha : (outerNonowners C).card=0) (s : Fin C.rim.size) (h : ℕ)
    (hw : h<width t s.val) (lim : t.ear=(indexAt t s.val (h+1)).val+1 → h+2≤width t s.val) :
    ∀ a∈strip t s.val h,a∈source D C L := by
  let w := width t s.val
  let v := P.S s
  let o (j : ℕ) := indexAt t s.val j
  let p (j : ℕ) := vertex D C v j
  let d : Fin 24 := shellId s
  have id₀ (j : ℕ) (hj : j≤w) : L.site (ownerId (o j))=D.boundary.owner (p (orient P.rev w j)) :=
    (L.owner_eq _).trans (congrArg D.boundary.owner (ch.vertex_eq s j hj))
  have ids : L.site d=C.rim.vertex v := L.shell_eq s
  have mark (j : ℕ) (hj : j≤w) : t.ear=(o j).val+1 ↔
      ∃ i,Ear D i ∧ D.boundary.next i=p (orient P.rev w j) := by
    rw [ch.mark_eq,ch.vertex_eq s j hj]
  have wv : w=span D C v := ch.width_eq s
  have hn : h<w := hw
  by_cases mid : t.ear=(o (h+1)).val+1
  · have more := lim mid
    change h+2≤w at more
    have a := id₀ h (by omega)
    have b := id₀ (h+1) (by omega)
    have c := id₀ (h+2) more
    have m := (mark (h+1) (by omega)).1 mid
    have source_faces :
        original D C L (ownerId (o h)) (ownerId (o (h+1))) (ownerId (o (h+2))) ∧
        original D C L (ownerId (o h)) (ownerId (o (h+2))) d := by
      cases H : P.rev
      · simp only [orient,H,Bool.false_eq_true,ite_false] at a b c m
        obtain ⟨⟨g,G⟩,f,F⟩ := cap_at D C hR hb ha v (l:=h) (by omega) m
        constructor
        · exact ⟨f,by rw [a,b,c]; exact F⟩
        · refine ⟨g,?_⟩; rw [a,c,ids,G]; ext x; simp; tauto
      · let j := w-h-2
        have z : w-h=j+2 := by dsimp [j]; omega
        have u : w-(h+1)=j+1 := by dsimp [j]; omega
        have e : w-(h+2)=j := by dsimp [j]; omega
        simp only [orient,H,ite_true,z,u,e] at a b c m
        obtain ⟨⟨g,G⟩,f,F⟩ := cap_at D C hR hb ha v (l:=j) (by dsimp [j]; omega) m
        constructor
        · refine ⟨f,?_⟩; rw [a,b,c,F]; ext x; simp [p]; tauto
        · refine ⟨g,?_⟩; rw [a,c,ids,G]; ext x; simp [p]; tauto
    have U := code_in_source D C L source_faces.1
    have V := code_in_source D C L source_faces.2
    intro x mem
    change x∈(if t.ear=(o (h+1)).val+1 then [_,_] else _) at mem
    rw [ite_eq_left mid] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e
    · rw [e]; exact U
    · rw [e]; exact V
  · by_cases left : t.ear=(o h).val+1
    · intro x mem
      change x ∈ (if t.ear = (o (h+1)).val+1 then _ else
        if t.ear = (o h).val+1 then [] else _) at mem
      rw [ite_eq_right mid,ite_eq_left left] at mem
      exact (List.not_mem_nil mem).elim
    have a := id₀ h (by omega)
    have b := id₀ (h+1) (by omega)
    have ml := (mark h (by omega)).not.mp left
    have mr := (mark (h+1) (by omega)).not.mp mid
    have face : original D C L (ownerId (o h)) (ownerId (o (h+1))) d := by
      cases H : P.rev
      · simp only [orient,H,Bool.false_eq_true,ite_false] at a b ml mr
        obtain ⟨f,F⟩ := single_at D C hR hb ha v (l:=h) (by omega) ml mr
        refine ⟨f,?_⟩; rw [a,b,ids,F]; ext x; simp [p]; tauto
      · let j := w-h-1
        have z : w-h=j+1 := by dsimp [j]; omega
        have e : w-(h+1)=j := by dsimp [j]; omega
        simp only [orient,H,ite_true,z,e] at a b ml mr
        obtain ⟨f,F⟩ := single_at D C hR hb ha v (l:=j) (by dsimp [j]; omega) mr ml
        refine ⟨f,?_⟩; rw [a,b,ids,F]; ext x; simp [p]; tauto
    intro x mem
    change x ∈ (if t.ear = (o (h+1)).val+1 then _ else
      if t.ear = (o h).val+1 then [] else _) at mem
    rw [ite_eq_right mid,ite_eq_right left] at mem
    have same : x = DiskCovering.N24.Lower.B14.AnnularPacket.code (o h).val (o (h+1)).val (14+s.val) := List.mem_singleton.mp mem
    have hit := code_in_source D C L (a := ownerId (o h)) (b := ownerId (o (h+1))) (c := d) face
    change DiskCovering.N24.Lower.B14.AnnularPacket.code (o h).val (o (h+1)).val (14+s.val) ∈ source D C L at hit
    exact same.symm ▸ hit

/-- Every face regenerated from the wire word is an original face of
this very cover, including the middle triangle when an ear is present. -/
theorem Chart.original_faces {t : Ticket} {P : Placement D C} (ch : Chart t P) (valid : ∀ s∈List.range t.size,∀ h∈List.range (t.word.getD s 0),
      ((t.word.take s).sum+h+1)%14+1=t.ear → h+2≤t.word.getD s 0)
    (L : Labels D C P.O P.S) (hR : R≤comparisonRadius) (hb : D.B=14)
    (ha : (outerNonowners C).card=0) : ∀ a∈t.faces,a∈NoAttachment.source D C L := by
  intro a mem
  obtain ⟨s,sm,entry⟩ := List.mem_flatMap.mp mem
  let q : Fin C.rim.size := ⟨s,by rw [←ch.size_eq]; exact List.mem_range.mp sm⟩
  rcases List.mem_cons.mp entry with head|tail
  · rw [head]; exact rim_code ch L q
  · obtain ⟨h,hm,step⟩ := List.mem_flatMap.mp tail
    have cap (e : t.ear=(indexAt t s (h+1)).val+1) : h+2≤width t s := by
      exact valid s sm h hm (by simpa [indexAt,ownerIndex,startAt,Nat.add_assoc] using e.symm)
    apply strip_source ch L hR hb ha q h (List.mem_range.mp hm) cap a
    change a ∈ t.stripFaces s h
    exact step

theorem Chart.source {t : Ticket} {P : Placement D C} (ch : Chart t P) (ok : t.check=true)
    (L : Labels D C P.O P.S) (hR : R≤comparisonRadius) (hb : D.B=14)
    (ha : (outerNonowners C).card=0) : ∀ a∈t.faces,a∈NoAttachment.source D C L := by
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  apply ch.original_faces _ L hR hb ha
  intro s hs h hh
  have guard := List.all_eq_true.mp (List.all_eq_true.mp valid s hs) h hh
  exact of_decide_eq_true guard

theorem Chart.no_ear_source {t : Ticket} {P : Placement D C} (ch : Chart t P) (noEar : t.ear=0)
    (L : Labels D C P.O P.S) (hR : R≤comparisonRadius) (hb : D.B=14)
    (ha : (outerNonowners C).card=0) : ∀ a∈t.faces,a∈NoAttachment.source D C L := by
  apply ch.original_faces _ L hR hb ha
  intro s _ h _ impossible
  omega

/-- A physical chart for any one of the 2,795 checked annular tickets
alone excludes the original cover. No named-face or matrix hypotheses
are needed by the caller. -/
theorem annular_terminal (i : Fin 2795) (P : Placement D C) (ch : Chart (DiskCovering.N24.Lower.B14.Annular.ticket i) P)
    (L : Labels D C P.O P.S) (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (hR : R≤comparisonRadius) : False :=
  (DiskCovering.N24.Lower.B14.Annular.ticket i).sound (DiskCovering.N24.Lower.B14.Annular.ok i) D C ch.size_eq hb hm ha (D.rho_lt.le.trans hR)
    P L (ch.source (DiskCovering.N24.Lower.B14.Annular.ok i) L hR hb ha)

end
end DiskCovering.N24.Lower.B14.NoAttachment
