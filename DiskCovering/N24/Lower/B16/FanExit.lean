module

public import DiskCovering.N24.Lower.B16.FanAlignment
public import DiskCovering.N24.Lower.B16.FanRoutes.Catalog

@[expose] public section

namespace DiskCovering.N24.Lower.B16.FanExit
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.RoutedFans DiskCovering.N24.Lower.B16.RoutedIncidence DiskCovering.N24.Lower.B16.ProfileDirectory DiskCovering.N24.Lower.B16.CoreFamilies DiskCovering.N24.Lower.B16.OriginalRodLabels
open scoped BigOperators Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hb : D.B=16) (C : ActualAnnulus D)

structure Reading where
  family : Fin 12
  t : List ℕ
  y : List ℕ
  lt : t.length=7
  ly : y.length=7
  count : t.sum+(source family).ears=16
  ears : y.sum=(source family).ears
  positive : ∀ v∈t,1≤v
  bounded : fits t y=true
  residual : (source family).ears≤1 →
    (p : DiskCovering.N24.Lower.B16.Profile.Row) → p.t=encode t → p.y=encode y →
    DiskCovering.N24.Lower.B16.Profile.check (source family) p=true → p.priceID=0 →
    Nonempty (Placement D hb C (source family) p)
  balance : ∀ cost∈(source family).bank.toList, DiskCovering.N24.Lower.B16.OuterLedger.Valid cost →
    (DiskCovering.N24.Lower.B16.Profile.paid B14.Leaf.actual cost (encode t) (encode y):ℝ)≤DiskCovering.N24.Lower.B16.Profile.facesPrice B14.Leaf.actual (source family).faces cost

/-- The true inner and outer face ledgers and the common cyclic address
supply both branches of the finite classification. -/
theorem from_geometry (hR : R≤comparisonRadius) (G : Geometry D hb C)
    : Nonempty (Reading D hb C) := by
  obtain ⟨lt,ly,total,ears,pos,fit⟩:=profile_counts D hb C hR G.short (shellOrder (D:=D) (C:=C) G.action)
  refine ⟨⟨G.family,DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G,DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G,lt,ly,?_,?_,pos,fit,
    (fun one p pt py checked zero=>DiskCovering.N24.Lower.B16.FanExit.Geometry.placement D hb C G hR p one pt py
      (DiskCovering.N24.Lower.B16.FanExit.Geometry.alignment D hb C G hR p one pt py)),?_⟩⟩
  · rw [G.earCount,←ears];exact total
  · exact ears.trans G.earCount.symm
  · intro cost mem valid
    let order:=shellOrder (D:=D) (C:=C) G.action
    have lower:=DiskCovering.N24.Lower.B16.OuterLedger.total D C hb hR G.short order cost valid
    obtain ⟨rows⟩:=DiskCovering.N24.Lower.B16.FanExit.Geometry.faceRows D hb C G
    have upper:=DiskCovering.N24.Lower.B16.InnerFaces.capacity D (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G) cost C G.family (D.rho_lt.le.trans hR)
      (DiskCovering.N24.Lower.B16.FanExit.Geometry.injective D hb C G) valid rows
    have ledger:=DiskCovering.N24.Lower.B16.OuterLedger.identity D C hb (DiskCovering.N24.Lower.B16.FanExit.Geometry.site D hb C G)
      (DiskCovering.N24.Lower.B16.FanExit.Geometry.injective D hb C G) (DiskCovering.N24.Lower.B16.FanExit.Geometry.interior D hb C G) order
      (shellSlot D C G.labels G.action) cost valid
    have credit:=DiskCovering.N24.Lower.B16.OuterLedger.credits cost valid
    change (DiskCovering.N24.Lower.B16.Profile.paid B14.Leaf.actual cost (encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
      (encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)):ℝ)/10^12+_≤_ at lower
    rw [ledger] at lower
    simp only [DiskCovering.N24.Lower.B16.Profile.facesPrice,Int.cast_add,Int.cast_sum]
    linarith only [lower,upper,credit]

theorem directory (i : Fin 12) (t y : List ℕ) (lt : t.length=7) (ly : y.length=7)
    (st : t.sum+(source i).ears=16) (sy : y.sum=(source i).ears)
    (hp : ∀ v∈t,1≤v) (hy : fits t y=true) :
    ∃ r,r.t=encode t ∧ r.y=encode y ∧ outcome (source i) r := by
  fin_cases i
  exacts [FanRoutes.Directory00.dispatch t y lt ly st sy hp hy,FanRoutes.Directory01.dispatch t y lt ly st sy hp hy,
    FanRoutes.Directory02.dispatch t y lt ly st sy hp hy,FanRoutes.Directory03.dispatch t y lt ly st sy hp hy,
    FanRoutes.Directory04.dispatch t y lt ly st sy hp hy,FanRoutes.Directory05.dispatch t y lt ly st sy hp hy,
    FanRoutes.Directory06.dispatch t y lt ly st sy hp hy,FanRoutes.Directory07.dispatch t y lt ly st sy hp hy,
    FanRoutes.Directory08.dispatch t y lt ly st sy hp hy,FanRoutes.Directory09.dispatch t y lt ly st sy hp hy,
    FanRoutes.Directory10.dispatch t y lt ly st sy hp hy,FanRoutes.Directory11.dispatch t y lt ly st sy hp hy]

/-- Route a priced row to its strict integer inequality or a zero-price row
to the stress, path, or phase obstruction on the physical face roster. -/
theorem excludes (hu : D.rho≤comparisonRadius) (r : Reading D hb C) : False := by
  let f:=source r.family
  obtain ⟨p,pt,py,checked,more⟩:=directory r.family r.t r.y r.lt r.ly r.count r.ears r.positive r.bounded
  by_cases zero : p.priceID=0
  · obtain ⟨physical⟩:=r.residual (DiskCovering.N24.Lower.B16.Profile.unpriced_ears checked zero) p pt py checked zero
    obtain ⟨a,t,_,fit⟩:=more zero physical.position physical.position_lt
    exact terminal_exit D hb C hu fit physical.sites physical.base physical.reversed
      physical.owners physical.root physical.faces
  · cases h : f.bank[p.priceID-1]? with
    | none =>
      have payment:=(Bool.and_eq_true_iff.mp checked).2
      simp [zero,f,h] at payment
    | some c =>
      have mem : c∈f.bank.toList := by
        have e := Array.mem_of_getElem? h
        simpa using e
      exact DiskCovering.N24.Lower.B16.Profile.refutes_priced checked zero h (by simpa [pt,py,f] using r.balance c mem (DiskCovering.N24.Lower.B16.Profile.selected_prices checked zero h))

include D hb in
/-- Exclude the sixteen-owner branch directly from its normalized cover. -/
theorem excludes_actual (hr : R≤comparisonRadius) : False := by
  obtain ⟨A⟩:=actual_annulus D hr hb
  obtain ⟨G⟩:=geometry D hb A hr (DiskCovering.N24.Lower.B16.CapRows.rows_of_full_lines D A hb hr DiskCovering.N24.Lower.B16.CapRows.full_cap_lines)
  obtain ⟨reading⟩:=from_geometry D hb A hr G
  exact excludes D hb A (D.rho_lt.le.trans hr) reading

end DiskCovering.N24.Lower.B16.FanExit
