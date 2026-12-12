module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandLabels
public import DiskCovering.N30.Lower.B15.PositiveCells.ShellWord
meta import DiskCovering.N30.Lower.B15.PositiveCells.BandLabels
meta import DiskCovering.N30.Lower.B15.PositiveCells.ShellWord

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows DiskCovering.N30.Lower.B15.PositiveCells.HighLabels
open Classification.MinimumStress
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def rowTag (t : Tri) : Finset Site := {t.1,t.2.1,t.2.2}

theorem shape : ∀ i : Fin 176,let r:=DiskCovering.N30.Lower.B15.Annulus.entry i
    r.faces=[] ∧ 2≤r.word.length ∧ r.word.length≤12 ∧
    (∀ j : Fin (band r.word).length, (rowTag ((band r.word).get j)).card=3 ∧
      ∀ x∈rowTag ((band r.word).get j),centerSlot r x=true) ∧
    Function.Injective (fun j : Fin (band r.word).length=>rowTag ((band r.word).get j)) := by
  native_decide

private theorem corners : ∀ i : Fin 176,∀ k : Fin (band (DiskCovering.N30.Lower.B15.Annulus.entry i).word).length,
    let t:=(band (DiskCovering.N30.Lower.B15.Annulus.entry i).word).get k
    t.2.2≠t.1 ∧ t.2.2≠t.2.1 := by native_decide

/-- The two literal boundary paths of a physical window. An oriented
triangle is specified only by its ordered labels and an original face. -/
structure Chart (r : Row) where
  reversed : Bool
  number : Fin 15≃Fin D.B
  center : Site→Fin D.m
  injective : Set.InjOn center {j | centerSlot r j=true}
  order : ∀ j,if reversed then D.boundary.next (number (DiskCovering.N30.Lower.B15.Annulus.next j))=number j
    else number (DiskCovering.N30.Lower.B15.Annulus.next j)=D.boundary.next (number j)
  owners : ∀ j,let a:=D.boundary.owner (number j)
    let b:=D.boundary.owner (D.boundary.next (number j))
    if reversed then center (right j)=a ∧ center (left j)=b
      else center (left j)=a ∧ center (right j)=b
  cell : ∀ t∈band r.word,∃ f : D.Face,
    (if reversed then (center t.2.1,center t.1) else (center t.1,center t.2.1))∈directedEdges (positiveTriangle f) ∧
    (rowTag t).image center=f.val

structure Labels (r : Row) : Prop where
  centers : ∀ j : Fin (band r.word).length,∀ x∈rowTag ((band r.word).get j),centerSlot r x=true
  unique : Function.Injective (fun j : Fin (band r.word).length=>rowTag ((band r.word).get j))
  distinct : ∀ j : Fin (band r.word).length, let t:=(band r.word).get j
    t.2.2≠t.1 ∧ t.2.2≠t.2.1

def pick {r : Row} (C : Chart D r) (j : Fin (band r.word).length) : D.Face :=
  (C.cell ((band r.word).get j) (List.get_mem (band r.word) j)).choose

theorem picked {r : Row} (C : Chart D r) (j : Fin (band r.word).length) :
    let t:=(band r.word).get j
    (if C.reversed then (C.center t.2.1,C.center t.1) else (C.center t.1,C.center t.2.1))∈
      directedEdges (positiveTriangle (pick D C j)) ∧ (rowTag t).image C.center=(pick D C j).val :=
  (C.cell ((band r.word).get j) (List.get_mem (band r.word) j)).choose_spec

theorem different {r : Row} (sh : Labels r) (C : Chart D r) : Function.Injective (pick D C) := by
  intro j k eq
  let a:= rowTag ((band r.word).get j)
  let b:= rowTag ((band r.word).get k)
  have same : a.image C.center=b.image C.center:=(picked D C j).2.trans
    ((congrArg Subtype.val eq).trans (picked D C k).2.symm)
  apply sh.unique
  apply Finset.Subset.antisymm
  · intro x hx
    have h : C.center x∈b.image C.center:=same ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y,hy,e⟩:=Finset.mem_image.mp h
    exact C.injective (sh.centers k y hy) (sh.centers j x hx) e ▸ hy
  · intro x hx
    have h : C.center x∈a.image C.center:=same.symm ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y,hy,e⟩:=Finset.mem_image.mp h
    exact C.injective (sh.centers j y hy) (sh.centers k x hx) e ▸ hy

variable {ρ : ℝ} (M : StrictModel ρ)

def fromOriginal {r : Row} (sh : Labels r) (C : Chart (original M).val r) : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M r := by
  exact {
    reversed:=C.reversed,number:=C.number,center:=C.center,injective:=C.injective,
    order:=C.order,owner:=C.owners,originalFace:=⟨pick _ C,different _ sh C⟩,
    oriented:=by
      intro j
      let t:=(band r.word).get j
      have h:=(picked _ C j)
      have ht (x : Site) (hx : x∈rowTag t) : C.center x∈(pick _ C j).val:=h.2 ▸ Finset.mem_image_of_mem _ hx
      have vt0 : centerSlot r t.1=true:=sh.centers j t.1 (by simp [rowTag,t])
      have vt1 : centerSlot r t.2.1=true:=sh.centers j t.2.1 (by simp [rowTag,t])
      have vt2 : centerSlot r t.2.2=true:=sh.centers j t.2.2 (by simp [rowTag,t])
      obtain ⟨ca,cb⟩:=sh.distinct j
      exact ⟨h.1,ht _ (by simp [rowTag,t]),
        fun eq=>ca (C.injective vt2 vt0 eq),
        fun eq=>cb (C.injective vt2 vt1 eq)⟩ }

def freeze {r : Row} (sh : Labels r) (A : Chart M.diagram r) : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M r :=
  fromOriginal M sh (M.trace_initial.symm ▸ A)

theorem excluded (hB : M.diagram.B=15) (hN : M.count≤30)
    {w : Classification.FaceStressModel.Leg (original M).val→ℝ}
    (H : Classification.LocalBalance.Balanced (scaled M) w) (i : Fin 176) (A : Chart M.diagram (DiskCovering.N30.Lower.B15.Annulus.entry i)) : False := by
  let sh : Labels (DiskCovering.N30.Lower.B15.Annulus.entry i):=⟨fun j=>((shape i).2.2.2.1 j).2,(shape i).2.2.2.2,corners i⟩
  exact DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.placement_excluded M hB hN H i ⟨freeze M sh A⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence
