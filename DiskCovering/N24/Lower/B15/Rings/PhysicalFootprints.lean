module

public import DiskCovering.N24.Lower.B15.Rings.Footprints

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Footprints
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Rings.OriginalMesh DiskCovering.N24.Lower.B15.Rings.ActualClock B14.Footprint DiskCovering.N24.Lower.B15.SharpMap DiskCovering.N24.Lower.B15.Circle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}
variable (core : Core) (W : Fans) (P : Placed D hb (codes core W))

def shell (s : Fin 8) := sh (Fin.castAdd 1 s)
def separate : Prop := ∀ (s : Fin 8) (i : Fin 15), P.site (shell s)≠P.site (i.castLE (by decide))

private theorem headFace (s : Fin 8) :
    ∃ f : D.Face,P.site (ow (offset W s.val))∈f.val ∧
      P.site (shell ((finRotate 8).symm s))∈f.val ∧ P.site (shell s)∈f.val := by
  apply P.faces
  apply List.mem_map.mpr
  refine ⟨head W s,?_,rfl⟩
  unfold mesh
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨s,rfl⟩))

private theorem adjacent {s : Fin 8} {i : Fin 15} (sep : separate core W P)
    {f : D.Face} (hs : P.site (shell s)∈f.val) (ho : P.site (i.castLE (by decide))∈f.val) :
    VoronoiAdjacent D.center (P.site (shell s)) (D.boundary.owner (originalIndex P i)) := by
  rw [←show P.site (i.castLE (by decide))=D.boundary.owner (originalIndex P i) from P.owner i]
  exact ⟨sep _ _,D.witness f,D.witness_nearest f hs,D.witness_nearest f ho⟩

private theorem nextOffset (total : offset W 8=15) (i : Fin 8) :
    ow (offset W (finRotate 8 i).val)=ow (offset W i.val+(W i).sum) := by
  have add : offset W (i.val+1)=offset W i.val+(W i).sum := by
    simp [offset,List.range_succ,Nat.mod_eq_of_lt i.isLt]
  rw [←add,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  by_cases lt : i.val+1<8
  · rw [Nat.mod_eq_of_lt lt]
  · have eq : i.val+1=8 := by have:=i.isLt;omega
    rw [eq, total]
    change ow 0 = ow 15
    rfl

private theorem fromStart (a d k : ℕ) (_hd : d≤4) (hk : k≤d) :
    originalIndex P (label15 (a+k))=
      run D (originalIndex P (label15 (a+(if P.reversed then d else 0))))
        (if P.reversed then d-k else k) := by
  apply Fin.ext
  rw [run, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  conv_rhs =>
    arg 2
    rw [hb]
  cases f:P.reversed <;> simp only [originalIndex,port,label15,f,Bool.false_eq_true,ite_true,ite_false,
    Nat.add_zero] <;> have z:=P.cut.isLt <;> omega

theorem onShell (hR : R≤comparisonRadius) (total : offset W 8=15) (bound : ∀ i,(W i).sum≤4)
    (sep : separate core W P) (s : Fin 8) :
    Covers D ((part W (shell s)).image (originalIndex P)) (D.center (P.site (shell s))) (3*comparisonRadius) := by
  let a:=offset W s.val
  let d:=(W s).sum
  have src:=headFace core W P s
  obtain ⟨f,own,_,endpoint⟩:=src
  have left:=adjacent core W P sep endpoint own
  obtain ⟨f',own',endpoint',_⟩:=headFace core W P (finRotate 8 s)
  rw [Equiv.symm_apply_apply] at endpoint'
  rw [nextOffset W total s] at own'
  have right:=adjacent core W P sep endpoint' own'
  let start:=originalIndex P (label15 (a+(if P.reversed then d else 0)))
  have fin (rev : P.reversed=false) : run D start d=originalIndex P (label15 (a+d)) := by
    simpa only [start,rev,Bool.false_eq_true,ite_false,Nat.add_zero] using
      (fromStart core W P a d d (bound s) (le_refl _)).symm
  have back (rev : P.reversed=true) : run D start d=originalIndex P (label15 a) := by
    simpa only [start,rev,ite_true,Nat.sub_zero,Nat.add_zero] using
      (fromStart core W P a d 0 (bound s) (Nat.zero_le _)).symm
  have whole : Covers D (chunk D start d) (D.center (P.site (shell s))) (3*comparisonRadius) := by
    apply block_cover_four_steps D hR _ _ _ (bound s)
    · cases rev:P.reversed
      · simpa only [start,rev,Bool.false_eq_true,ite_false,Nat.add_zero,a] using left
      · simpa only [start,rev,ite_true,a,d] using right
    · cases rev:P.reversed
      · rw [fin rev];exact right
      · rw [back rev];exact left
  apply of_subset D _ whole
  intro k hk
  have sv : (shell s).val=15+s.val := rfl
  have ss:=s.isLt
  simp only [part,sv,show ¬15+s.val<15 by omega,ite_false,show 15+s.val<23 by omega,
    dite_eq_left,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt ss] at hk
  obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp vm
  have jle : j≤d := Nat.le_of_lt_succ (Finset.mem_range.mp jm)
  rw [fromStart core W P a d j (bound s) jle]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by split <;> omega),rfl⟩

theorem source (hR : R≤comparisonRadius) (total : offset W 8=15) (bound : ∀ i,(W i).sum≤4)
    (sep : separate core W P) : Source P W := by
  intro v
  by_cases own : v.val<15
  · let j : Fin 15:=⟨v.val,own⟩
    have key : v=j.castLE (by decide) := Fin.ext rfl
    have lab : label15 v.val=j := Fin.ext (Nat.mod_eq_of_lt own)
    simp only [part,ite_eq_left own,lab,Finset.image_singleton]
    rw [key,P.owner]
    exact directly_owned D hR (originalIndex P j)
  by_cases sh : v.val<23
  · let s : Fin 8:=⟨v.val-15,by omega⟩
    have eq : v=shell s := Fin.ext (by change v.val=15+(v.val-15);omega)
    rw [eq]
    exact onShell core W P hR total bound sep s
  · simp only [part,ite_eq_right own,dite_eq_right sh,Finset.image_empty]
    exact fun i h=>False.elim (Finset.notMem_empty i h)

end
end DiskCovering.N24.Lower.B15.Rings.Footprints
