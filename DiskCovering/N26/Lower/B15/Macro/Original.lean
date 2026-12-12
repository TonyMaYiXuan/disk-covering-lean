module

public import DiskCovering.N26.Lower.B15.Macro.Catalog
public import DiskCovering.N26.Lower.B15.Macro.Winding.Catalog
public import DiskCovering.N26.Lower.Minimality.RimCoordinates

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

section
variable {D}

/-- The actual advances are read from the external positive stars of the
original block, starting at an arbitrary one of its labelled shell sites. -/
def wordAt (b : Fin A.rim.size) : List Nat :=
  List.ofFn fun i : Fin A.rim.size => A.advance (sector A b i.val)

private theorem prefix_eq (b : Fin A.rim.size) (i : Nat) (hi : i≤A.rim.size) :
    advanceBefore (wordAt A b) i=prefixN A b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i<A.rim.size := by omega
    rw [advanceBefore,ih (by omega)]
    have hj : i<(wordAt A b).length := by simpa only [wordAt,List.length_ofFn] using h
    rw [List.getElem?_eq_getElem hj,Option.getD_some]
    have here : (wordAt A b)[i]'hj = A.advance (sector A b i) := List.getElem_ofFn hj
    rw [here]
    simp only [prefixN,Finset.sum_range_succ]

end

def arcOf (hb : D.B=15) (b : Fin D.B) : Pin ≃ Fin D.B :=
  (finCongr hb.symm).trans (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b))

theorem arc_next (hb : D.B=15) (b : Fin D.B) (i : Pin) :
    arcOf D hb b (finRotate 15 i)=D.boundary.next (arcOf D hb b i) := by
  change rotateAt b (finCongr hb.symm (finRotate 15 i))=D.boundary.next (rotateAt b (finCongr hb.symm i))
  rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]

def pinOf (i : Nat) : Pin := ⟨i%15,by omega⟩

theorem arc_prefix (hb : D.B=15) (b : Fin D.B) (i : Nat) :
    arcOf D hb b (pinOf i)=D.boundary.next^[i] b := by
  rw [show D.boundary.next=finRotate D.B by funext j; exact (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) j]
  apply Fin.ext
  change ((finRotate D.B)^[i%15] b).val=_
  rw [finRotate_iterate_val,finRotate_iterate_val]
  rw [show i%15=i%D.B from congrArg (i % ·) hb.symm,Nat.add_mod_mod]

def labels (hb : D.B=15) (first : Fin D.B) (b : Fin A.rim.size) (deep : Fin D.m)
    (v : Center) : Fin D.m :=
  if v.val<15 then D.boundary.owner (arcOf D hb first (pinOf v.val)) else
  if v.val<15+A.rim.size then A.rim.vertex (sector A b (v.val-15)) else deep

theorem lab_owner (hb : D.B=15) (first : Fin D.B) (b : Fin A.rim.size) (z : Fin D.m) (i : Nat) :
    labels D A hb first b z (centerOf (i%15))=D.boundary.owner (arcOf D hb first (pinOf i)) := by
  have hi : i%15<15 := Nat.mod_lt _ (by decide)
  have h26 : i%15<26 := by omega
  simp [labels,centerOf,hi,Nat.mod_eq_of_lt h26,pinOf]

theorem lab_shell (hb : D.B=15) (first : Fin D.B) (b : Fin A.rim.size) (z : Fin D.m)
    (hsize : A.rim.size≤10) (i : Nat) (hi : i<A.rim.size) :
    labels D A hb first b z (centerOf (15+i))=A.rim.vertex (sector A b i) := by
  have h₁ : 15+i<26 := by omega
  have h₂ : 15+i<15+A.rim.size := by omega
  simp [labels,centerOf,Nat.mod_eq_of_lt h₁,h₂]

theorem previous_sector (b : Fin A.rim.size) (i : Nat) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (sector A b i)=sector A b ((i+A.rim.size-1)%A.rim.size) := by
  let k := A.rim.size
  have hk : 0<k := by dsimp [k]; have := A.seven; omega
  apply (finRotate A.rim.size).injective
  change finRotate A.rim.size ((finRotate A.rim.size).symm (sector A b i))=_
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [sector,finRotate_iterate_val,finRotate_val]
  change (b.val+i)%k=(((b.val+((i+k-1)%k))%k)+1)%k
  rw [Nat.mod_add_mod,add_right_comm b.val _ 1,Nat.add_mod_mod,Nat.add_assoc,
    Nat.add_comm 1 (i+k-1),show i+k-1+1=i+k by omega,←Nat.add_assoc,Nat.add_mod_right]

/-- Every ordinary (uncapped, full-block) macro uses the real outside OII
faces. No isometry, face assignment, pin assignment, or Schur inequality
is passed to the caller. -/
theorem labelled_ring_at (hRim : A.rim.size≤10) (hb : D.B=15)
    (w : List Nat) (hk : w.length=A.rim.size) (b : Fin A.rim.size) (first : Fin D.B) (z : Fin D.m)
    (address : ∀ i<A.rim.size, A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (sector A b i))=
      D.boundary.next^[advanceBefore w i] first) :
    ∃ T : Realization D ⟨w,0,[]⟩, T.label=labels D A hb first b z := by
  let lab := labels D A hb first b z
  refine ⟨⟨arcOf D hb first,arc_next D hb first,lab,?_,?_⟩,rfl⟩
  · intro i
    have h := lab_owner D A hb first b z i.val
    simpa [lab,pinOf,Nat.mod_eq_of_lt i.isLt] using h
  · intro f hf
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hf
    have hi : i<A.rim.size := by simpa [hk] using List.mem_range.mp mem
    let s := sector A b i
    let prev := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim s
    have hp : A.supportOwner prev=D.boundary.next^[advanceBefore w i] first := address i hi
    have hn : finRotate A.rim.size prev=s := (finRotate A.rim.size).apply_symm_apply s
    have bridge := (join_triangle A prev).1
    rw [hn,hp] at bridge
    let j := (i+A.rim.size-1)%A.rim.size
    have hj : j<A.rim.size := Nat.mod_lt _ (by have := A.seven; omega)
    have psite : prev=sector A b j := previous_sector D A b i
    refine ⟨A.rim.outsideFace prev,?_⟩
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · simp only [lab,lab_owner,arc_prefix,bridge,Finset.mem_insert_self]
    · rw [hk]
      change labels D A hb first b z (centerOf (15+j)) ∈ (A.rim.outsideFace prev).val
      rw [lab_shell D A hb first b z hRim j hj,←psite,bridge]
      simp
    · simp only [lab,lab_shell D A hb first b z hRim i hi,bridge]
      simp [s]

theorem labelled_ring (hRim : A.rim.size≤10) (hb : D.B=15)
    (full : originalBlock A.root=interiorSites D.center) (ho : IsEmpty (OwnerFace D.center))
    (b : Fin A.rim.size) (z : Fin D.m) : ∃ T : Realization D ⟨wordAt A b,0,[]⟩,
      T.label=labels D A hb (A.ownerAt full b 0) b z := by
  apply labelled_ring_at D A hRim hb _ (by simp [wordAt]) b _ z
  intro i hi
  rw [prefix_eq A b i hi.le,←A.ownerAt_first full]
  exact cumulative_first A full ho b i

theorem actual_ring (hRim : A.rim.size≤10) (hb : D.B=15)
    (full : originalBlock A.root=interiorSites D.center) (ho : IsEmpty (OwnerFace D.center))
    (b : Fin A.rim.size) : Nonempty (Realization D ⟨wordAt A b,0,[]⟩) := by
  obtain ⟨T,_⟩ := labelled_ring D A hRim hb full ho b (D.boundary.owner (A.ownerAt full b 0))
  exact ⟨T⟩

theorem lab_deep (hb : D.B=15) (first : Fin D.B) (b : Fin A.rim.size) (z : Fin D.m)
    (h8 : A.rim.size=8) : labels D A hb first b z (centerOf 23)=z := by
  simp [labels,centerOf,h8]

def refuted := patterns ++ Winding.Residual.B15Macro.patterns

theorem refuted_sound {D' : RadialStrictVoronoiCover 26 R} {p : Pattern} (T : Realization D' p)
    (h : p∈refuted) (cap : R≤workingUpper) : False := by
  rcases List.mem_append.mp h with hx|hx
  · exact excludes T hx cap
  · exact Winding.Residual.B15Macro.excludes T hx cap

theorem actual_ring_excluded (hRim : A.rim.size≤10) (hb : D.B=15)
    (full : originalBlock A.root=interiorSites D.center) (ho : IsEmpty (OwnerFace D.center))
    (b : Fin A.rim.size) (hs : (⟨wordAt A b,0,[]⟩ : Pattern)∈refuted) (cap : R≤workingUpper) : False := by
  obtain ⟨T⟩ := actual_ring D A hRim hb full ho b
  exact refuted_sound T hs cap

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
