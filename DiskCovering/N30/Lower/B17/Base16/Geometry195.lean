module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.N30.Lower.B17.Base16.Geometry194
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
open scoped Classical BigOperators Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "v" => fun j : ℕ=>R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev

structure Three (rev : Bool) where
  face : Fin 3→(((Classification.MinimumStress.original M).val).Face)
  tip : Fin 3→Fin (((Classification.MinimumStress.original M).val).m)
  mark : ∀i : Fin 3,Mark (Classification.MinimumStress.original M).val rev (face i) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (4+i.val))) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (4+i.val+1))) (tip i)
  inner : ∀i,face i∉collarSet R
  distinct : Function.Injective face

theorem consecutive (j : ℕ) (lo : j+2<R.K) (o : Fin (((Classification.MinimumStress.original M).val).B)) {f g : (((Classification.MinimumStress.original M).val).Face)} {y z : Fin (((Classification.MinimumStress.original M).val).m)}
    (L : Mark (Classification.MinimumStress.original M).val rev f (v j) (v (j+1)) y) (U : Mark (Classification.MinimumStress.original M).val rev g (v (j+1)) (v (j+2)) z)
    (A : Mark (Classification.MinimumStress.original M).val rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.witnessFace R rev j) (v j) ((((Classification.MinimumStress.original M).val).boundary.owner) o) (v (j+1)))
    (B : Mark (Classification.MinimumStress.original M).val rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.witnessFace R rev (j+1)) (v (j+1)) ((((Classification.MinimumStress.original M).val).boundary.owner) o) (v (j+2))) : f≠g:=by
  intro eq
  have tagL:=mark_names L;have tagU:=mark_names U
  let a:=v j;let b:=v (j+1);let c:=v (j+2);let p:=(((Classification.MinimumStress.original M).val).boundary.owner) o
  have ab : a≠b:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M R (by omega) (by omega) (by omega)
  have ac : a≠c:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M R (by omega) lo (by omega)
  have bc : b≠c:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M R (by omega) lo (by omega)
  have hi (u : Fin R.K) : R.shell u≠p:=off_owner R u o
  have fa : a∈f.val:=by rw [tagL];simp [a]
  have fb : b∈f.val:=by rw [tagL];simp [b]
  have fc : c∈f.val:=by rw [eq,tagU];simp [c]
  have aa := mark_names A;have bb:=mark_names B
  let l:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.witnessFace R rev j;let r:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.witnessFace R rev (j+1)
  have aL : a∈l.val:=by rw [aa];simp [a]
  have bL : b∈l.val:=by rw [aa];simp [b]
  have pL : p∈l.val:=by rw [aa];simp [p]
  have cR : c∈r.val:=by rw [bb];simp [c]
  have pR : p∈r.val:=by rw [bb];simp [p]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent (((Classification.MinimumStress.original M).val).normalizedCover) (((Classification.MinimumStress.original M).val).prepared.private_points)
    (face_edge (((Classification.MinimumStress.original M).val).normalizedCover) f ab fa fb) (face_edge (((Classification.MinimumStress.original M).val).normalizedCover) f ac fa fc)
    (face_edge (((Classification.MinimumStress.original M).val).normalizedCover) l (hi _) aL pL) (face_edge (((Classification.MinimumStress.original M).val).normalizedCover) f bc fb fc)
    (face_edge (((Classification.MinimumStress.original M).val).normalizedCover) l (hi _) bL pL) (face_edge (((Classification.MinimumStress.original M).val).normalizedCover) r (hi _) cR pR)

include hb in
theorem separated (d : twoZero W) : Nonempty (Three M R rev):=by
  have edges (i : Fin 3) := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.chart_edge R rev (4+i.val)
  choose face tip inside marks using edges
  have sz:=R.size
  have payment := of_decide_eq_true (Bool.and_eq_true_iff.mp d.2.2.2.2).2
  let o:=SixRing.Bank.ownerIndex (a:=(((Classification.MinimumStress.original M).val).boundary.next) C.first) rev hb ((3:ℕ):Fin 16)
  have sso (j : ℕ) (hi : j<R.K) (eq : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.finishAt W j=3) :
      Mark (Classification.MinimumStress.original M).val rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.witnessFace R rev j) (v j) ((((Classification.MinimumStress.original M).val).boundary.owner) o) (v (j+1)):=by
    simpa only [o,eq] using DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.sso_mark R rev hb hi
  have a:=sso 4 (by omega) payment.1
  have b:=sso 5 (by omega) payment.2.1
  have c:=sso 6 (by omega) payment.2.2
  have ab : face 0≠face 1:=consecutive M R 4 (by omega) o (marks 0) (marks 1) a b
  have bc : face 1≠face 2:=consecutive M R 5 (by omega) o (marks 1) (marks 2) b c
  have ac : face 0≠face 2:=by
    intro eq
    have left : (face 0).val={v 4,v 5,tip 0}:=mark_names (marks 0)
    have right : (face 2).val={v 6,v 7,tip 2}:=mark_names (marks 2)
    have p : v 6∈({v 4,v 5,tip 0}:Finset _):=by rw [←left,eq,right];simp
    have q : v 7∈({v 4,v 5,tip 0}:Finset _):=by rw [←left,eq,right];simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at p q
    have dis {i j : ℕ} (hi : i<R.K) (hj : j<R.K) (ne : i≠j) : v i≠v j:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.slot_apart M R hi hj ne
    have e:= (p.resolve_left (dis (by omega) (by omega) (by decide))).resolve_left (dis (by omega) (by omega) (by decide))
    have f:= (q.resolve_left (dis (by omega) (by omega) (by decide))).resolve_left (dis (by omega) (by omega) (by decide))
    exact dis (by omega) (by omega) (by decide) (e.trans f.symm)
  refine ⟨⟨face,tip,marks,inside,?_⟩⟩
  intro ⟨i,hi⟩ ⟨j,hj⟩ same
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · rfl
  · exact (ab same).elim
  · exact (ac same).elim
  · exact (ab same.symm).elim
  · rfl
  · exact (bc same).elim
  · exact (ac same.symm).elim
  · exact (bc same.symm).elim
  · rfl

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
end
