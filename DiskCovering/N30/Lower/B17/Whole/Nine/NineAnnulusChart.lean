module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Chart
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.EighteenFan.OuterPairs Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical

abbrev Word := Fin 9 → List ℕ
abbrev Mark := Fin 17 ⊕ Fin 9
abbrev Triple := Mark × Mark × Mark
def pos9 (i : ℕ) : Fin 9 := ⟨i%9,Nat.mod_lt _ (by decide)⟩
def pos17 (j : ℕ) : Fin 17 := ⟨j%17,Nat.mod_lt _ (by decide)⟩
def owner (j : ℕ) : Mark := .inl (pos17 j)
def shell (i : ℕ) : Mark := .inr (pos9 i)
def offset (w : Word) (i k : ℕ) := ∑ j∈Finset.range k,(w (pos9 i)).getD j 0
def extent (w : Word) (i : ℕ) := offset w i (w (pos9 i)).length
def start (w : Word) (i : ℕ) := ∑ j∈Finset.range i,extent w j

def tiles (w : Word) (i k : ℕ) : List Triple :=
  let j:=start w i+offset w i k
  if (w (pos9 i)).getD k 0=2 then
    [(owner j,owner (j+1),owner (j+2)),(owner j,owner (j+2),shell i)]
  else [(owner j,owner (j+1),shell i)]

def outer (w : Word) (i : ℕ) := (List.range (w (pos9 i)).length).flatMap (tiles w i)
def junction (w : Word) (i : ℕ) : Triple := (shell i,owner (start w (i+1)),shell (i+1))
def faces (w : Word) : List Triple := (List.range 9).flatMap (outer w) ++ (List.range 9).map (junction w)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

def raw : Word := fun i=>List.ofFn (jump M P full (shellAt M P i.val))
def idx (j : ℕ) := path M.diagram (B18.Planar.B18Actual.RunGeometry.origin M P) j
def label : Mark → Fin M.diagram.m
  | .inl j => O M.diagram (idx M P j.val)
  | .inr i => P.vertex (shellAt M P i.val)

def original (t : Triple) : Prop := ∃ f : M.diagram.Face,
  f.val={label M P t.1,label M P t.2.1,label M P t.2.2}

theorem wrap (size : P.size=9) (i : ℕ) :
    shellAt M P (pos9 i).val=shellAt M P i:=by
  apply Fin.ext;simp [shellAt,pos9,size]

theorem raw_cost (size : P.size=9) (i j : ℕ) :
    (raw M P full (pos9 i)).getD j 0=B18.Planar.B18Actual.RunGeometry.cost M P full (shellAt M P i) j:=by
  have hs : shellAt M P (pos9 i).val=shellAt M P i:=wrap M P size i
  dsimp only [raw];rw [hs]
  by_cases h : j<width M P full (shellAt M P i) <;>
    simp [List.getD_eq_getElem?_getD,B18.Planar.B18Actual.RunGeometry.cost,h]

theorem raw_offset (size : P.size=9) (i k : ℕ) :
    offset (raw M P full) i k=B18.Planar.B18Actual.RunGeometry.offset M P full (shellAt M P i) k:=by
  simp only [offset,B18.Planar.B18Actual.RunGeometry.offset,raw_cost M P full size]

theorem raw_extent (size : P.size=9) (i : ℕ) :
    extent (raw M P full) i=B18.Planar.B18Actual.RunGeometry.steps M P full (shellAt M P i):=by
  simp only [extent,raw_offset M P full size,raw,List.length_ofFn,wrap M P size,B18.Planar.B18Actual.RunGeometry.steps]

theorem raw_start (size : P.size=9) (i : ℕ) :
    start (raw M P full) i=B18.Planar.B18Actual.RunGeometry.walked M P full i:=by
  simp only [start,B18.Planar.B18Actual.RunGeometry.walked,raw_extent M P full size]

theorem owner_label (hb : M.diagram.B=17) (j : ℕ) :
    label M P (owner j)=O M.diagram (idx M P j):=by
  apply congrArg (O M.diagram)
  apply Fin.ext
  simp only [idx,pos17,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

theorem shell_label (size : P.size=9) (i : ℕ) :
    label M P (shell i)=P.vertex (shellAt M P i):=congrArg P.vertex (wrap M P size i)

private theorem tile_original (hb : M.diagram.B=17) (size : P.size=9)
    (span : MixedSpan M.diagram) (i k : ℕ) (hk : k<(raw M P full (pos9 i)).length)
    {t : Triple} (ht : t∈tiles (raw M P full) i k) : original M P t:=by
  let D:=M.diagram
  let s:=shellAt M P i
  let w:=raw M P full
  let p:=start w i+offset w i k
  have fit : k<width M P full s:=by simpa only [raw,List.length_ofFn,wrap M P size] using hk
  let j : Fin (width M P full s):=⟨k,fit⟩
  let f:=atom M P full s j
  have base : left M P full s j=idx M P p:=by
    dsimp only [idx,p,w]
    rw [raw_start M P full size,raw_offset M P full size,←B15.PositiveCells.ShellFan.path_add M,
      ←B18.Planar.B18Actual.RunGeometry.base_at_of_span M P full span]
    exact B18.Planar.B18Actual.RunGeometry.serial_at_of_span M P full span s k fit.le
  have amount : (w (pos9 i)).getD k 0=jump M P full s j:=
    (raw_cost M P full size i k).trans (dite_eq_left fit)
  have next₁ : idx M P (p+1)=N D (idx M P p):=path_step D _ _
  have next₂ : idx M P (p+2)=N D (N D (idx M P p)):=by
    change idx M P ((p+1)+1)=_
    rw [show idx M P ((p+1)+1)=N D (idx M P (p+1)) from path_step D _ _,next₁]
  have labels:=(atom_incidence M P full s j).1
  change f.val={P.vertex s,O D (left M P full s j),O D (right M P full s j)} at labels
  rcases jump_shape_of_span M P full span s j with ⟨one,right,_⟩|⟨two,right,ear⟩
  · have src : tiles w i k=[(owner p,owner (p+1),shell i)]:=by
      change (if (w (pos9 i)).getD k 0=2 then _ else _)=_
      dsimp only [p]
      simp only [amount,one,show ¬(1:ℕ)=2 by decide,ite_false]
    rw [src,List.mem_singleton] at ht
    subst t
    refine ⟨f,?_⟩
    rw [labels,right,base]
    simp only [owner_label M P hb,shell_label M P size,next₁]
    dsimp only [D,s];ext v;simp [Finset.mem_insert,Finset.mem_singleton];tauto
  · have src : tiles w i k=[(owner p,owner (p+1),owner (p+2)),(owner p,owner (p+2),shell i)]:=by
      change (if (w (pos9 i)).getD k 0=2 then _ else _)=_
      rw [amount,two,ite_eq_left rfl]
    rw [src,List.mem_cons,List.mem_singleton] at ht
    rcases ht with rfl|rfl
    · refine ⟨face D (left M P full s j),?_⟩
      rw [triple D ear.same.symm,base]
      simp only [owner_label M P hb,next₁,next₂];dsimp only [D]
    · refine ⟨f,?_⟩
      rw [labels,right,base]
      simp only [owner_label M P hb,shell_label M P size,next₂]
      dsimp only [D,s];ext v;simp [Finset.mem_insert,Finset.mem_singleton];tauto

private theorem junction_original (hb : M.diagram.B=17) (size : P.size=9)
    (span : MixedSpan M.diagram) (i : ℕ) : original M P (junction (raw M P full) i):=by
  let s:=shellAt M P i
  have endAt := B18.Planar.B18Actual.RunGeometry.base_at_of_span M P full span (i+1)
  rw [B18.Planar.B18Actual.RunGeometry.first,shell_step] at endAt
  change B15.PositiveCells.ShellFan.index M P ((finRotate P.size).symm (finRotate P.size s))=_ at endAt
  rw [Equiv.symm_apply_apply] at endAt
  refine ⟨P.outsideFace s,?_⟩
  rw [P.outside_vertices]
  change _={label M P (shell i),label M P (owner (start (raw M P full) (i+1))),label M P (shell (i+1))}
  rw [owner_label M P hb,shell_label M P size,shell_label M P size,raw_start M P full size,shell_step]
  change _={P.vertex s,O M.diagram (path M.diagram _ _),P.vertex (finRotate P.size s)}
  have ho : O M.diagram (index M P s)=P.support s:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P s
  rw [←endAt,ho]
  ext v;simp [or_comm]

/-- Every triangle in the computed decorated list has exactly its three original
labels. In particular both triangles at a marked jump have distinct roles. -/
theorem original_faces (hn : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=9) :
    ∀t∈faces (raw M P full),original M P t:=by
  have span:=Classification.ShortCaps.mixed_span_seventeen M.diagram hb hn (M.diagram.rho_lt.trans radius_lt_upperRadius)
  intro t ht
  rcases List.mem_append.mp ht with legs|junc
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp legs
    obtain ⟨k,hk,ht⟩:=List.mem_flatMap.mp hi
    exact tile_original M P full hb size span i k (List.mem_range.mp hk) ht
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp junc
    exact junction_original M P full hb size span i

end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Chart
