module

public import DiskCovering.N24.Lower.B14.NoAttachment
public import DiskCovering.N24.Lower.B14.DirectedCover

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

def appendSites {a b : ℕ} {V : Type*} (f : Fin a ↪ V) (g : Fin b ↪ V)
    (sep : ∀ i k,f i≠g k) : Fin (a+b) ↪ V where
  toFun := Fin.addCases f g
  inj' := by
    intro x; refine Fin.addCases ?_ ?_ x
    · intro i y; refine Fin.addCases ?_ ?_ y
      · intro j eq; exact congrArg (Fin.castAdd b) (f.injective (by simpa using eq))
      · intro j eq; exact False.elim (sep i j (by simpa using eq))
    · intro i y; refine Fin.addCases ?_ ?_ y
      · intro j eq; exact False.elim (sep j i (by simpa using eq.symm))
      · intro j eq; exact congrArg (Fin.natAdd a) (g.injective (by simpa using eq))

/-- The normalized owner and rim indices may already include an arbitrary
rotation and reflection. Lower-cardinality maps never enter this bridge. -/
structure Labels {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
    (O : Fin 14 ≃ Fin D.B) (S : Fin C.rim.size ≃ Fin C.rim.size) where
  site : Fin 24 ↪ Fin D.m
  owner_eq : ∀ i : Fin 14,site ⟨i.val,by have:=i.isLt; omega⟩=D.boundary.owner (O i)
  shell_eq : ∀ i : Fin C.rim.size,site ⟨14+i.val,by have:=C.upper; have:=i.isLt; omega⟩=C.rim.vertex (S i)
  deep_labels : ∀ v∈deepSites D.center,∃ i : Fin 24,14+C.rim.size ≤ i.val ∧ site i=v
  tail_deep : ∀ i : Fin 24,14+C.rim.size ≤ i.val → site i∈deepSites D.center
  complete : ∀ v,∃ i,site i=v

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

def labels (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (O : Fin 14 ≃ Fin D.B) (S : Fin C.rim.size ≃ Fin C.rim.size) : Labels D C O S := by
  classical
  let k := C.rim.size
  let d := 10-k
  have cnt := C.counts
  have lim := C.upper
  have deepCard : (deepSites D.center).card=d := by dsimp [d,k]; omega
  let A : Fin 14 ↪ Fin D.m := ⟨fun i=>D.boundary.owner (O i),D.owner_injective.comp O.injective⟩
  let B : Fin k ↪ Fin D.m := ⟨fun i=>C.rim.vertex (S i),C.rim.vertex.injective.comp S.injective⟩
  let E := (Finset.equivFinOfCardEq deepCard).symm
  let H : Fin d ↪ Fin D.m := ⟨fun i=>(E i).val,fun _ _ eq=>E.injective (Subtype.ext eq)⟩
  have bint (i) : B i∈interiorSites D.center := originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem (S i))).1
  have bsh (i) : B i∈shellSites D.center := (Finset.mem_inter.mp (C.rim.vertex_mem (S i))).2
  have hdeep (i) : H i∈deepSites D.center := (E i).property
  have sep (i j) : B i≠H j := fun eq=>(Finset.mem_sdiff.mp (hdeep j)).2 (eq ▸ bsh i)
  let Q := appendSites B H sep
  have interior (y : Fin (k+d)) : Q y∈interiorSites D.center := by
    refine Fin.addCases ?_ ?_ y
    · intro i; simpa [Q,appendSites] using bint i
    · intro i; simpa [Q,appendSites] using (Finset.mem_sdiff.mp (hdeep i)).1
  have sep' (i y) : A i≠Q y := fun eq=>mem_interiorSites.mp (interior y)
    (eq ▸ D.boundary.owner_boundary (O i))
  let P := appendSites A Q sep'
  have sz : 14+(k+d)=24 := by dsimp [d,k]; omega
  let F : Fin 24 ↪ Fin D.m := (finCongr sz.symm).toEmbedding.trans P
  have own (i : Fin 14) : F ⟨i.val,by have:=i.isLt; omega⟩=A i := by
    change P (Fin.castAdd (k+d) i)=A i
    simp [P,appendSites]
  have shell (i : Fin k) : F ⟨14+i.val,by have:=i.isLt; dsimp [k] at *; omega⟩=B i := by
    change P (Fin.natAdd 14 (Fin.castAdd d i))=B i
    simp [P,Q,appendSites]
  have tail (i : Fin d) : F ⟨14+k+i.val,by have:=i.isLt; omega⟩=H i := by
    have same : (finCongr sz.symm) ⟨14+k+i.val,by have:=i.isLt; omega⟩ =
        Fin.natAdd 14 (Fin.natAdd k i) := Fin.ext (by change 14+k+i.val=14+(k+i.val); omega)
    change P ((finCongr sz.symm) _)=_
    rw [same]; simp [P,Q,appendSites]
  have represented (v : Fin D.m) (vd : v∈deepSites D.center) :
      ∃ i : Fin 24,14+k ≤ i.val ∧ F i=v := by
    let t := E.symm ⟨v,vd⟩
    refine ⟨⟨14+k+t.val,by have:=t.isLt; omega⟩,by change 14+k≤14+k+t.val; omega,?_⟩
    rw [tail]; exact congrArg Subtype.val (E.apply_symm_apply ⟨v,vd⟩)
  refine ⟨F,own,shell,represented,?_,?_⟩
  · intro i hi
    let t : Fin d := ⟨i.val-(14+k),by have:=i.isLt; dsimp [k] at *; omega⟩
    have he : (⟨14+k+t.val,by have:=t.isLt; omega⟩ : Fin 24)=i :=
      Fin.ext (by change 14+k+(i.val-(14+k))=i.val; change 14+k ≤ i.val at hi; omega)
    rw [←he,tail]
    exact hdeep t
  · intro v
    by_cases o : v∈unitBoundaryCells D.center
    · obtain ⟨i,hi⟩ := (D.owner_iff v).mp o
      refine ⟨⟨(O.symm i).val,by have:=(O.symm i).isLt; omega⟩,(own _).trans ?_⟩
      change D.boundary.owner (O (O.symm i))=v
      rw [O.apply_symm_apply]; exact hi
    have m : v∈originalBlock C.root := by
      by_contra h
      have z : v∈outerNonowners C := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr o,h⟩
      rw [Finset.card_eq_zero.mp ha] at z; exact Finset.notMem_empty _ z
    by_cases sh : v∈shellSites D.center
    · have im : v∈Finset.univ.image C.rim.vertex := by rw [C.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨m,sh⟩
      obtain ⟨i,_,vi⟩ := Finset.mem_image.mp im
      let t := S.symm i
      refine ⟨⟨14+t.val,by have:=t.isLt; dsimp [k] at *; omega⟩,(shell t).trans ?_⟩
      change C.rim.vertex (S (S.symm i))=v
      rw [S.apply_symm_apply]; exact vi
    obtain ⟨i,_,hv⟩ := represented v (Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr o,sh⟩)
    exact ⟨i,hv⟩

/-- Complete integer face source using all actual labels, in either
coordinate orientation. Priors on a guessed triangulation are unnecessary. -/
def source {O S} (L : Labels D C O S) : Finset ℕ :=
  ((Finset.univ : Finset (Fin 24 × Fin 24 × Fin 24)).filter (fun t=>
    t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ ∃ f : VoronoiFace D.center,
      f.val={L.site t.1,L.site t.2.1,L.site t.2.2})).image
    (fun t=>tripleCode t.1 t.2.1 t.2.2)

theorem source_is_original {O S} (L : Labels D C O S) {code : ℕ} (hc : code∈source D C L) :
    HasOriginalFace D L.site code := by
  obtain ⟨⟨a,b,c⟩,hm,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨ab,bc,f,hf⟩ := (Finset.mem_filter.mp hm).2
  exact ⟨a,b,c,f,ab,bc,rfl,hf⟩

end
end DiskCovering.N24.Lower.B14.NoAttachment
