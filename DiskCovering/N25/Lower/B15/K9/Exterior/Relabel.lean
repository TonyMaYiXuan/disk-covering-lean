module

public import DiskCovering.N25.Lower.B15.K9.Exterior.OrderedWord

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def rim (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 9) : Fin 9 :=
  ⟨m.index j.val,m.index_lt j.val⟩

def edgeLabel (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 9) : Fin 9 :=
  if m.reversed then rim m (nextShell j) else rim m j

private theorem rim_injective (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) : Function.Injective (rim m) := by
  intro i j h
  have hv := congrArg Fin.val h
  have := i.isLt
  have := j.isLt
  have := m.shift.isLt
  apply Fin.ext
  cases hr : m.reversed <;> simp [rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr] at hv <;> omega

def centerIndex (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 10) : Fin 10 :=
  if hj : j.val<9 then Core.NineCore.shellVertex (rim m ⟨j.val,hj⟩) else j

def siteIndex (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (v : Fin 25) : Fin 25 :=
  if hv : v.val<15 then v else inner (centerIndex m ⟨v.val-15,by have := v.isLt; omega⟩)

private theorem center_injective (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) :
    Function.Injective (centerIndex m) := by
  intro i j h
  by_cases hi : i.val<9 <;> by_cases hj : j.val<9
  · simp only [centerIndex,dite_eq_left hi,dite_eq_left hj] at h
    have hr : rim m ⟨i.val,hi⟩ = rim m ⟨j.val,hj⟩ :=
      Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h)
    exact Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (rim_injective m hr))
  · simp only [centerIndex,dite_eq_left hi,dite_eq_right hj] at h
    have hv := congrArg Fin.val h
    change (rim m ⟨i.val,hi⟩).val=j.val at hv
    have := (rim m ⟨i.val,hi⟩).isLt
    omega
  · simp only [centerIndex,dite_eq_right hi,dite_eq_left hj] at h
    have hv := congrArg Fin.val h
    change i.val=(rim m ⟨j.val,hj⟩).val at hv
    have := (rim m ⟨j.val,hj⟩).isLt
    omega
  · simpa only [centerIndex,dite_eq_right hi,dite_eq_right hj] using h

theorem site_injective (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) :
    Function.Injective (siteIndex m) := by
  intro i j h
  by_cases hi : i.val<15 <;> by_cases hj : j.val<15
  · simpa only [siteIndex,dite_eq_left hi,dite_eq_left hj] using h
  · simp only [siteIndex,dite_eq_left hi,dite_eq_right hj] at h
    have hv := congrArg Fin.val h
    simp only [inner,Fin.val_mk] at hv
    omega
  · simp only [siteIndex,dite_eq_right hi,dite_eq_left hj] at h
    have hv := congrArg Fin.val h
    simp only [inner,Fin.val_mk] at hv
    omega
  · simp only [siteIndex,dite_eq_right hi,dite_eq_right hj] at h
    have hv := congrArg Fin.val h
    simp only [inner,Fin.val_mk] at hv
    have hc := center_injective m (Fin.ext (Nat.add_left_cancel hv))
    have hx := congrArg Fin.val hc
    change i.val-15=j.val-15 at hx
    exact Fin.ext (by omega)

theorem out_index (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (i : Fin 15) :
    siteIndex m (out i)=out i := by simp [siteIndex,out,i.isLt]
theorem inner_index (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 10) :
    siteIndex m (inner j)=inner (centerIndex m j) := by
  have hj : ¬(inner j).val<15 := by change ¬15+j.val<15; omega
  rw [siteIndex,dite_eq_right hj]
  apply congrArg (fun x => inner (centerIndex m x))
  apply Fin.ext
  change 15+j.val-15=j.val
  omega
theorem shell_index (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 9) :
    siteIndex m (shell j)=shell (rim m j) := by
  rw [show shell j=inner (Core.NineCore.shellVertex j) from rfl,inner_index]
  simp [centerIndex,Core.NineCore.shellVertex,j.isLt,inner,shell]

private theorem forward (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 9) (h : m.reversed=false) :
    nextShell (rim m j)=rim m (nextShell j) := by
  apply Fin.ext
  have := j.isLt
  have := m.shift.isLt
  simp [nextShell,rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,h]; omega
private theorem backward (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (j : Fin 9) (h : m.reversed=true) :
    nextShell (rim m (nextShell j))=rim m j := by
  apply Fin.ext
  have := j.isLt
  have := m.shift.isLt
  simp [nextShell,rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,h]; omega

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
  (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)
  (w : Word) (outer : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9)

def Matches : Prop :=
  ∀j, outer.index (fanEnd w j).val=(DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB (edgeLabel m j)).val

def label : Fin 25 ↪ Fin C.m :=
  (⟨siteIndex m,site_injective m⟩ : Fin 25 ↪ Fin 25).trans (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB outer)

def original (hit : Matches C D P hB w outer m) : SparseOriginal C w where
  site := label C D P hB outer m
  boundary := D
  edge := fun j => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P (edgeLabel m j)
  original := by
    intro j
    let e := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P (edgeLabel m j)
    have ho : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB outer (fanEnd w j)=C.centralSupporter D e := Fin.ext (hit j)
    change (D.outsideFace e).val={DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB outer (siteIndex m (out (fanEnd w j))),
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB outer (siteIndex m (shell j)),
      DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB outer (siteIndex m (shell (nextShell j)))}
    rw [D.outside_vertices,out_index,shell_index,shell_index,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_out,ho,
      C.centralSupporter_owner,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_shell,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_shell]
    rw [show finRotate D.size e = DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P (nextShell (edgeLabel m j)) from
      (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge_next C D P _).symm]
    cases hr : m.reversed
    · simp only [e,edgeLabel,hr,Bool.false_eq_true,ite_false,forward m j hr]
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    · simp only [e,edgeLabel,hr,ite_true,backward m j hr]
      ext i
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
  ownerIndex := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB outer
  owner := by
    intro j
    change C.boundary.owner (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.owner C hB outer j)=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB outer (siteIndex m (out j))
    rw [out_index,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_out]
  count := hB
  order := ⟨outer,fun _ => rfl⟩

def labels (hit : Matches C D P hB w outer m) : CoreLabels (original C D P hB w outer m hit) where
  params := P
  index := centerIndex m
  binding := by
    intro j
    change DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site C D P hB outer (siteIndex m (inner j)) =
      Core.NineCore.Actual.label C D P (centerIndex m j)
    rw [inner_index,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.site_inner]

def supports (j : Fin 9) : Fin 15 := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB (edgeLabel m j)

def word (rev : Bool) : Word := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (supports C D P hB m) rev

theorem matches_word (rev : Bool) : Matches C D P hB (word C D P hB m rev)
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order (supports C D P hB m) rev) m :=
  DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.original_end (supports C D P hB m) rev

def pullFace (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (f : Finset Nat) : Finset Nat :=
  (Finset.univ.filter (fun j : Fin 10 => (centerIndex m j).val∈f)).image Fin.val

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel
