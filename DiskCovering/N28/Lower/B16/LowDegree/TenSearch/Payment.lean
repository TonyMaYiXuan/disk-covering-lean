module

public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open Geometry.Basic.OrthogonalPhase (reflected)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.MarkedRing DiskCovering.N28.Lower.B16.LowDegree.WideCore

def fillCycle (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (nodes : List Site) : Option (List WideCore.Payment.Triple) := do
  let a←nodes.head?
  let b←nodes.getLast?
  WideCore.Payment.fill X nodes.length a (nodes.tail.take (nodes.length-2)) b

/-- An internal deep vertex may occur inside a central subpolygon. Cut once
along a bridge to that vertex. The two occurrences cancel in the independently
checked signed perimeter. -/
def filling (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (arcs : List Arc) : Option (List WideCore.Payment.Triple) :=
  let ns:=arcs.map DiskCovering.N28.Lower.Energy.Area.Network.Arc.i
  (fillCycle X ns).orElse fun _=> ([42,43]:List Site).findSome? fun z=>
    if ns.contains z then none else (List.range ns.length).findSome? fun i=>do
      let p:=ns.drop i++ns.take i
      let a←p.head?
      fillCycle X (a::z::p)

def paidCut (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) (arcs : List Arc) (cap : ℚ) :=
  (filling X arcs).any fun tris=>
    decide ((tris.length:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤cap) &&
    tris.all (fun f=>WideCore.Payment.trueFace X f.a f.b f.c) && DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees arcs (tris.flatMap WideCore.Payment.trace)

def extra (X : Finset DiskCovering.N28.Lower.B16.LowDegree.WideCore.Face) : Charge→Bool
  | .face a b c _ _ _ _ => WideCore.Payment.trueFace X a b c
  | .upperArea arcs _ cap => paidCut X arcs cap
  | _ => false

def base (w : List Nat) (v : ℚ) (q : Charge) := DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w q || DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt.extra w v q

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {rev : Bool}
variable (S : Reading 10 A.rim.size rev) (L : FrameSites S)

theorem physical {Y : Site→Point} (hn : NormalizedCover d upperRadius)
    (hY : ∀ j,WideCore.Payment.isSite j=true→Y j=reflected rev (d (L.T.node (WideCore.Payment.index j))))
    (q : Charge) (ok : extra L.T.patch q=true) : q.Physical Y := by
  cases q <;> try contradiction
  case face a b c x y t pay => exact WideCore.Payment.triangle L.T rev hn hY ok
  case upperArea a m cap =>
    obtain ⟨tris,_,h⟩:=(Option.any_eq_true _ _).mp ok
    obtain ⟨li,bal⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨num,actual⟩:=Bool.and_eq_true_iff.mp li
    exact WideCore.Payment.cut_from L.T rev hn hY tris num actual bal

theorem excludes (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) (hp : PrivateWitnesses d σ)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    (slots : coversSlots (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true) (v : ℚ)
    (pay : DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt.canPay (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) L.T.patch v=true) (b : Σ keys,Block keys)
    (r : Row) (hr : r∈b.2.rows)
    (ok : ∀ q∈r.charges,base (DiskCovering.N28.Lower.Classification.AnnularReading.word A S) v q=true ∨ extra L.T.patch q=true) : False := by
  obtain ⟨O,H⟩:=DiskCovering.N28.Lower.Classification.AnnularReading.actual_faces A S h16 (by decide) Q ho
  let w:=DiskCovering.N28.Lower.Classification.AnnularReading.word A S
  let tail (j : Site):=reflected rev (d (L.T.node (WideCore.Payment.index j)))
  let M:=layoutWith S O H h16 (by decide) tail
  have len : w.length=10:=DiskCovering.N28.Lower.Classification.AnnularReading.word_length A S
  have read (j : Site) (hj : WideCore.Payment.isSite j=true) :
      M.point j=reflected rev (d (L.T.node (WideCore.Payment.index j))) := by
    obtain ⟨lo,hi⟩:=of_decide_eq_true hj
    by_cases sh : j.val<42
    · let i : Fin 10:=⟨j.val-32,by omega⟩
      let t : Fin w.length:=Fin.cast len.symm i
      have solid : WideCore.Payment.index j=shell i:=by
        apply Fin.ext; simp [WideCore.Payment.index,shell,i,Fin.ofNat,Nat.mod_eq_of_lt (show j.val-32<12 by omega)]
      have eq:=M.shellSite t
      have id : siteAt (32+i.val)=j:=by apply Fin.ext; simp only [siteAt,i,Fin.val_ofNat,Nat.add_sub_of_le lo,Nat.mod_eq_of_lt j.isLt]
      change M.point (siteAt (32+i.val))=reflected rev (d (A.rim.vertex (((UnmarkedRing.Reading.castSource len S)).map t))) at eq
      rw [cast_map,id] at eq
      rw [solid,L.onShell]; exact eq
    · have h₁ : ¬j.val<16:=by omega
      have h₂ : ¬j.val<32:=by omega
      have h₃ : ¬j.val<32+(DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.w S).length := by
        rw [show (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.w S).length = 10 from len]
        omega
      simp only [UnmarkedRing.Layout.point, dite_eq_right h₁, dite_eq_right h₂, dite_eq_right h₃]
      rfl
  obtain ⟨hm,z,hz,loss⟩:=DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt.has_loss S L h16 Q hp pay
  apply DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.2.checked_rows r hr) M.point
  intro q hq
  rcases ok q hq with valid|central
  · rcases Bool.or_eq_true_iff.mp valid with basic|debt
    · exact physical_points_with S O H tail h16 (by decide) ho hn hu hx hd slots q basic
    · exact DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Debt.physical S O H (by decide) h16 Q ho hu hp v hm hz loss tail slots debt
  · exact physical S L hn read q central

end
end DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Payment
