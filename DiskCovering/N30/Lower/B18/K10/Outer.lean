module

public import DiskCovering.N30.Lower.B18.K10.Bare.Grammar
public import DiskCovering.N30.Lower.B18.K10.Network

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices Classification.ShortSeparator
open B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Fin.NatCast

abbrev Site := Fin 18 ⊕ (Fin 10 ⊕ Bool)
structure Word where
  width : Fin 10 → ℕ
  skip : ∀ i : Fin 10, Fin (width i) → Bool

def own (j : Nat) : Site := .inl (Fin.ofNat 18 j)
def shell (i : Fin 10) : Site := .inr (.inl i)
def cost (w : Word) (i : Fin 10) (k : Nat) :=
  if h : k<w.width i then (if w.skip i ⟨k,h⟩ then 2 else 1) else 0
def offset (w : Word) (i : Fin 10) (k : Nat) := ∑ j∈Finset.range k,cost w i j
def steps (w : Word) (i : Fin 10) := offset w i (w.width i)
def «prefix» (w : Word) (k : Nat) := ∑ j∈Finset.range k,steps w (j : Fin 10)

def singleRow (i : Fin 10) (q : Nat) : Finset Site := {shell i,own q,own (q+1)}
def earRow (q : Nat) : Finset Site := {own q,own (q+1),own (q+2)}
def skippedRow (i : Fin 10) (q : Nat) : Finset Site := {shell i,own q,own (q+2)}
def rimRow (w : Word) (i : Fin 10) : Finset Site := {shell i,shell (i+1),own («prefix» w (i.val+1))}
def entryRows (w : Word) (i : Fin 10) (j : Fin (w.width i)) : Finset (Finset Site) :=
  let q:=«prefix» w i.val+offset w i j.val
  if w.skip i j then {earRow q,skippedRow i q} else {singleRow i q}

def raw (w : Word) (A X Y B : Finset (Fin 10)) : Finset (Finset Site) :=
  ((Bare.B18Actual.BareGrammar.rows A X Y B).image (Finset.image Sum.inr) ∪ Finset.univ.image (rimRow w)) ∪
    Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows w i))

open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center

def shellIdx (i : Fin 10) := i.cast hk.symm
theorem shell_at (k : Nat) : shellIdx M P hk (k : Fin 10)=shellAt M P k := by
  apply Fin.ext
  simp only [shellIdx,shellAt,Fin.val_cast,Fin.val_natCast,hk]

def originalWord : Word where
  width i := B15.PositiveCells.ShellFan.width M P whole (shellIdx M P hk i)
  skip i j := decide (jump M P whole (shellIdx M P hk i) j=2)

theorem true_cost (span : Classification.ShortCaps.MixedSpan D) (i : Fin 10) (k : Nat) :
    cost (originalWord M P hk whole) i k=Planar.B18Actual.RunGeometry.cost M P whole (shellIdx M P hk i) k := by
  by_cases h : k<B15.PositiveCells.ShellFan.width M P whole (shellIdx M P hk i)
  · rcases jump_shape_of_span M P whole span (shellIdx M P hk i) ⟨k,h⟩ with ⟨one,_,_⟩|⟨two,_,_⟩ <;>
      simp [cost,originalWord,Planar.B18Actual.RunGeometry.cost, *]
  · simp [cost,originalWord,Planar.B18Actual.RunGeometry.cost,h]

theorem true_offset (span : Classification.ShortCaps.MixedSpan D) (i : Fin 10) (k : Nat) :
    offset (originalWord M P hk whole) i k=Planar.B18Actual.RunGeometry.offset M P whole (shellIdx M P hk i) k :=
  Finset.sum_congr rfl (fun j _=>true_cost M P hk whole span i j)

theorem true_prefix (span : Classification.ShortCaps.MixedSpan D) (k : Nat) :
    «prefix» (originalWord M P hk whole) k=Planar.B18Actual.RunGeometry.walked M P whole k := by
  apply Finset.sum_congr rfl
  intro j _
  change offset (originalWord M P hk whole) (j : Fin 10) _=Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P j)
  rw [true_offset M P hk whole span]
  change Planar.B18Actual.RunGeometry.steps M P whole (shellIdx M P hk (j : Fin 10))=_
  rw [shell_at M P hk]

def interpret (hb : M.diagram.B=18) (x y : Fin M.diagram.m) : Site → Fin M.diagram.m
  | .inl i=>O D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M P hb i)
  | .inr z=>Bare.B18Actual.BareGrammar.label M P hk x y z

theorem turn (hb : M.diagram.B=18) (k : Nat) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P k = DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M P hb (Fin.ofNat 18 k) := by
  apply Fin.ext
  rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  simp only [hb]
  change (_+k)%18=(_+k%18)%18
  rw [Nat.add_mod_mod]

private theorem own_at (hb : M.diagram.B=18) (x y : Fin M.diagram.m) (k : Nat) :
    interpret M P hk hb x y (own k)=O D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P k) :=
  congrArg (O D) (turn M P hb k).symm

theorem own_succ (k : Nat) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P (k+1)=N D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P k) := by
  unfold DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt
  exact Classification.ShortCaps.path_step D _ k

private theorem rim_label (hb : M.diagram.B=18) (x y : Fin M.diagram.m) (i : Fin 10) :
    interpret M P hk hb x y (shell i)=P.vertex (shellAt M P i.val) := by
  change P.vertex (i.cast hk.symm)=_
  apply congrArg P.vertex
  apply Fin.ext
  simp [shellAt,hk,Nat.mod_eq_of_lt i.isLt]

include hk in
private theorem next_shell (i : Fin 10) : shellAt M P (i+1).val=shellAt M P (i.val+1) := by
  apply Fin.ext
  simp [shellAt,hk,Fin.val_add]

theorem rim_face (span : Classification.ShortCaps.MixedSpan D) (hb : M.diagram.B=18) (x y : Fin M.diagram.m) (i : Fin 10) :
    (rimRow (originalWord M P hk whole) i).image (interpret M P hk hb x y) =
      (P.outsideFace (shellIdx M P hk i)).val := by
  have h := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.rim_face M P whole span i.val
  have same : shellIdx M P hk i=shellAt M P i.val := by simpa using shell_at M P hk i.val
  rw [same,h]
  simp only [rimRow,Finset.image_insert,Finset.image_singleton,own_at,rim_label,true_prefix M P hk whole span,next_shell M P hk i]

theorem entry_faces (span : Classification.ShortCaps.MixedSpan D) (hb : M.diagram.B=18) (x y : Fin M.diagram.m) (i : Fin 10)
    (j : Fin ((originalWord M P hk whole).width i)) :
    (entryRows (originalWord M P hk whole) i j).image (Finset.image (interpret M P hk hb x y)) =
      let s:=shellIdx M P hk i
      let u:=left M P whole s j
      let f:=atom M P whole s j
      if jump M P whole s j=2 then {(face D u).val,f.val} else {f.val} := by
  let s:=shellIdx M P hk i
  let q:=«prefix» (originalWord M P hk whole) i.val+offset (originalWord M P hk whole) i j.val
  have index : shellAt M P i.val=s := by simpa [s] using (shell_at M P hk i.val).symm
  have h := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.face_at M P whole span i.val
  rw [index] at h
  specialize h j
  have starts := Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span s j.val j.isLt.le
  change left M P whole s j=path D (Planar.B18Actual.RunGeometry.first M P s) (Planar.B18Actual.RunGeometry.offset M P whole s j.val) at starts
  have base := Planar.B18Actual.RunGeometry.base_at_of_span M P whole span i.val
  rw [index] at base
  rw [base,B15.PositiveCells.ShellFan.path_add] at starts
  have realQ : q=Planar.B18Actual.RunGeometry.walked M P whole i.val+Planar.B18Actual.RunGeometry.offset M P whole s j.val := by
    dsimp only [q]; rw [true_prefix M P hk whole span, true_offset M P hk whole span]
  have org : left M P whole s j=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P q := by rw [realQ]; exact starts
  have name : interpret M P hk hb x y (shell i)=P.vertex s := (rim_label M P hk hb x y i).trans (congrArg _ index)
  dsimp only at h ⊢
  rw [←realQ] at h
  rcases h with ⟨one,_,f⟩|⟨two,_,pure,f⟩
  · have other : jump M P whole s j≠2 := by omega
    change (if (originalWord M P hk whole).skip i j then ({earRow q,skippedRow i q} : Finset (Finset Site)) else {singleRow i q}).image _=_
    have skip : (originalWord M P hk whole).skip i j=false := by
      change decide (jump M P whole s j=2)=false
      exact decide_eq_false_iff_not.mpr other
    simp only [skip,Bool.false_eq_true,ite_false,Finset.image_singleton,
      singleRow,Finset.image_insert,name,own_at,own_succ]
    rw [ite_eq_right other,f]
  · change (if (originalWord M P hk whole).skip i j then ({earRow q,skippedRow i q} : Finset (Finset Site)) else {singleRow i q}).image _=_
    have skip : (originalWord M P hk whole).skip i j=true := by
      change decide (jump M P whole s j=2)=true
      simp [two]
    simp only [skip,ite_true,Finset.image_insert,
      Finset.image_singleton,earRow,skippedRow,name,own_at,show q+2=q+1+1 by rfl,own_succ,←pure,←f]
    rw [ite_eq_left two,org]

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
