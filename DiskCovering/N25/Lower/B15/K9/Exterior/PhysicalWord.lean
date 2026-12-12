module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreFaces

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

noncomputable section

/-- Measure every actual outside-face owner from the owner preceding shell zero. -/
def coordinate (a : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) : Fin 15 :=
  ⟨(if rev then (a 8).val + 15 - (a j).val else (a j).val + 15 - (a 8).val)%15,
    Nat.mod_lt _ (by decide)⟩

def word (a : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) : Nat :=
  ((coordinate a rev j).val+15-(coordinate a rev (prevShell j)).val)%15

private theorem before_next (n : Nat) : prevShell (rimAt (n+1))=rimAt n := by
  apply Fin.ext
  change ((n+1)%9+8)%9=n%9
  omega

private theorem prefix_correct (a : Fin 9 → Fin 15) (rev : Bool) (n : Nat) :
    fanPrefix (word a rev) n %15 = (coordinate a rev (prevShell (rimAt n))).val := by
  induction n with
  | zero =>
    change 0 = (coordinate a rev 8).val
    have ha := (a 8).isLt
    cases rev <;> simp [coordinate]
  | succ n ih =>
    rw [before_next]
    change (fanPrefix (word a rev) n +
      ((coordinate a rev (rimAt n)).val+15-(coordinate a rev (prevShell (rimAt n))).val)%15)%15 = _
    have := (coordinate a rev (rimAt n)).isLt
    have := (coordinate a rev (prevShell (rimAt n))).isLt
    omega

theorem endpoint (a : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    fanEnd (word a rev) j = coordinate a rev j := by
  apply Fin.ext
  have hx : rimAt j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hp := prefix_correct a rev j.val
  rw [hx] at hp
  change ((fanPrefix (word a rev) j.val%15)+
    ((coordinate a rev j).val+15-(coordinate a rev (prevShell j)).val)%15)%15 = _
  have := (coordinate a rev j).isLt
  have := (coordinate a rev (prevShell j)).isLt
  omega

theorem seam (a : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    fanEnd (word a rev) (prevShell j)=fanStart (word a rev) j := by
  rw [endpoint]
  apply Fin.ext
  have h := prefix_correct a rev j.val
  have hx : rimAt j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [hx] at h
  exact h.symm

def order (a : Fin 9 → Fin 15) (rev : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15 := ⟨a 8,rev⟩

theorem original_end (a : Fin 9 → Fin 15) (rev : Bool) (j : Fin 9) :
    (order a rev).index (fanEnd (word a rev) j).val = (a j).val := by
  rw [endpoint]
  have := (a j).isLt
  have := (a 8).isLt
  cases rev <;> simp [order,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,coordinate] <;> omega

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count = 15)

def edge (j : Fin 9) : Fin D.size := Fin.cast (Core.NineCore.Actual.boundary_size C D P).symm j

theorem edge_next (j : Fin 9) :
    edge C D P (nextShell j) = finRotate D.size (edge C D P j) := by
  apply Fin.ext
  simp only [edge,nextShell,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    Core.NineCore.Actual.boundary_size C D P]

def supporter (j : Fin 9) : Fin 15 := Fin.cast hB (C.centralSupporter D (edge C D P j))

def owner (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i : Fin 15) : Fin C.boundary.count :=
  Fin.cast hB.symm ⟨m.index i.val,m.index_lt i.val⟩

private theorem owner_injective (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) :
    Function.Injective (owner C hB m) := by
  intro i j h
  have hv := congrArg Fin.val h
  change m.index i.val = m.index j.val at hv
  have := i.isLt
  have := j.isLt
  have := m.shift.isLt
  apply Fin.ext
  cases hr : m.reversed <;> simp [DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr] at hv <;> omega

private theorem outer_ne_inner (i : Fin C.boundary.count) (j : Fin 10) :
    C.boundary.owner i ≠ Core.NineCore.Actual.label C D P j := by
  intro he
  have h := C.centralCutData.interior (Core.NineCore.Actual.label_mem C D P j)
  exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp h) (he ▸ C.boundary.owner_boundary i)

def siteRaw (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (v : Fin 25) : Fin C.m :=
  if hv : v.val<15 then C.boundary.owner (owner C hB m ⟨v.val,hv⟩)
  else Core.NineCore.Actual.label C D P ⟨v.val-15,by have := v.isLt; omega⟩

def site (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : Fin 25 ↪ Fin C.m where
  toFun := siteRaw C D P hB m
  inj' := by
    intro i j h
    by_cases hi : i.val<15
    · by_cases hj : j.val<15
      · simp only [siteRaw,dite_eq_left hi,dite_eq_left hj] at h
        exact Fin.ext (congrArg (Fin.val : Fin 15 → ℕ)
          (owner_injective C hB m (C.boundary.owner_injective h)))
      · simp only [siteRaw,dite_eq_left hi,dite_eq_right hj] at h
        exact False.elim (outer_ne_inner C D P _ _ h)
    · by_cases hj : j.val<15
      · simp only [siteRaw,dite_eq_right hi,dite_eq_left hj] at h
        exact False.elim (outer_ne_inner C D P _ _ h.symm)
      · simp only [siteRaw,dite_eq_right hi,dite_eq_right hj] at h
        have hv := congrArg Fin.val ((Core.NineCore.Actual.label C D P).injective h)
        change i.val-15=j.val-15 at hv
        exact Fin.ext (by omega)

theorem site_out (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i : Fin 15) :
    site C D P hB m (out i) = C.boundary.owner (owner C hB m i) := by
  change siteRaw C D P hB m (out i) = _
  simp [siteRaw,out,i.isLt]

theorem site_inner (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i : Fin 10) :
    site C D P hB m (inner i) = Core.NineCore.Actual.label C D P i := by
  change siteRaw C D P hB m (inner i) = _
  have hi : ¬(inner i).val<15 := by change ¬15+i.val<15; omega
  rw [siteRaw,dite_eq_right hi]
  apply congrArg (Core.NineCore.Actual.label C D P)
  apply Fin.ext
  change 15+i.val-15=i.val
  omega

theorem site_shell (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (j : Fin 9) :
    site C D P hB m (shell j) = D.vertex (edge C D P j) := by
  rw [show shell j=inner (Core.NineCore.shellVertex j) from rfl,site_inner,Core.NineCore.Actual.label_shell]
  rfl

def attached (w : Word) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (bind : ∀j, m.index (fanEnd w j).val = (supporter C D P hB j).val) :
    SparseOriginal C w where
  site := site C D P hB m
  boundary := D
  edge := edge C D P
  original := by
    intro j
    have ho : owner C hB m (fanEnd w j) = C.centralSupporter D (edge C D P j) := Fin.ext (bind j)
    rw [D.outside_vertices,site_out,ho,C.centralSupporter_owner,site_shell,site_shell,edge_next]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  ownerIndex := owner C hB m
  owner := fun i => (site_out C D P hB m i).symm
  count := hB
  order := ⟨m,fun _ => rfl⟩

def attachedLabels (w : Word) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (bind : ∀j, m.index (fanEnd w j).val = (supporter C D P hB j).val) :
    CoreLabels (attached C D P hB w m bind) where
  params := P
  index := id
  binding := site_inner C D P hB m

theorem attached_faces (w : Word) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (bind : ∀j, m.index (fanEnd w j).val = (supporter C D P hB j).val) :
    (attachedLabels C D P hB w m bind).faces = Core.NineCore.Actual.actualFaces C D P := by
  let K := attachedLabels C D P hB w m bind
  have same (f : Finset Nat) (hf : f∈Core.NineCore.Actual.actualFaces C D P) : K.pull f = f := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hv).2
    · intro hi
      have hb := Finset.mem_range.mp (Core.NineCore.Actual.actual_face_subset C D P hf hi)
      exact Finset.mem_image.mpr ⟨⟨i,hb⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  change (Core.NineCore.Actual.actualFaces C D P).image K.pull = Core.NineCore.Actual.actualFaces C D P
  ext f
  constructor
  · intro hf
    obtain ⟨a,ha,haf⟩ := Finset.mem_image.mp hf
    rwa [←haf,same a ha]
  · intro hf
    exact Finset.mem_image.mpr ⟨f,hf,same f hf⟩

def original (rev : Bool) :
    SparseOriginal C (word (supporter C D P hB) rev) :=
  attached C D P hB _ _ (original_end (supporter C D P hB) rev)

def labels (rev : Bool) : CoreLabels (original C D P hB rev) where
  params := P
  index := id
  binding := site_inner C D P hB (order (supporter C D P hB) rev)

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord
