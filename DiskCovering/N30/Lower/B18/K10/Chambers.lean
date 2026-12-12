module

public import DiskCovering.N30.Lower.B18.K10.LayerTrial

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped Classical

/-- Mark both the receiving shell and the skipped owner's actual offset. -/
def cuts (one : Bool) : List Tag:=
  if one then (List.range 10).flatMap fun i=>(List.range 3).map fun j=>some (i,j)
  else [none]

theorem mem_cuts (w : List Nat) (t : Tag) (length : w.length=10)
    (small : ∀v∈w,v≤4) (ok : t∈Scalar.B18Actual.TenScalarDomain.tags w) : t∈cuts t.isSome:=by
  cases t with
  | none=>simp [cuts]
  | some z=>
    obtain ⟨i,j⟩:=z
    obtain ⟨s,near,fits⟩:=List.mem_flatMap.mp ((List.mem_cons.mp ok).resolve_left (by simp))
    obtain ⟨v,offset,same⟩:=List.mem_map.mp fits
    have center:s=i:=congrArg Prod.fst (Option.some.inj same)
    have cut:v=j:=congrArg Prod.snd (Option.some.inj same)
    subst s;subst v
    have inside:=List.mem_range.mp near
    have hi:i<w.length:=by omega
    have width:=small (w[i]) (List.getElem_mem hi)
    have pos:=List.mem_range.mp offset
    rw [List.getD_eq_getElem w 0 hi] at pos
    simp only [cuts,Option.isSome_some,ite_true]
    exact List.mem_flatMap.mpr ⟨i,near,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩

def center (a b : Nat) (one : Bool) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :=
  !DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) ||
    (let cap:=Caps.B18Actual.TenCapScore.limit a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
     let zeros:=Caps.B18Actual.TenCapEmpty.book a b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)
     (cuts one).all fun t=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.rootWith a b c cap zeros t).val)

def complete (a b : Nat) (one : Bool) :=
  (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices a b).checkAll (center a b one)

def rootWithM (a b : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (table : DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.Shelf)
    (ht : table = DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.prepare c)
    (structureAt : Degrees.B18Actual.TenPrefixDegree.Info)
    (hs : structureAt = Degrees.B18Actual.TenPrefixDegree.info (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))
    (cap : Int) (zeros : List Caps.B18Actual.TenCapEmpty.Cut) (t : Tag) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.rootWith a b c cap zeros t).val) := do
  let allowed := fun p => Degrees.B18Actual.TenPrefixDegree.check structureAt t p && Caps.B18Actual.TenCapEmpty.check zeros t p
  let res ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.eval
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.killed a b c table)
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.test a b c table)
    allowed cap t 10 18 []
  return ⟨res.val, by
    subst ht; subst hs
    exact res.property.trans (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.rootWith a b c cap zeros t).property.symm⟩

def centerM (a b : Nat) (one : Bool) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (center a b one c)) := do
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if hc : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C = false then
    return ⟨true, by simp [center, C, hc]⟩
  else
    have hc' : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C = true := by
      cases h : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C <;> simp_all
    let cap := Caps.B18Actual.TenCapScore.limit a b C
    let zeros := Caps.B18Actual.TenCapEmpty.book a b C
    let table := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.prepare c
    let structureAt := Degrees.B18Actual.TenPrefixDegree.info C
    let res ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.all
      (fun t => (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.rootWith a b c cap zeros t).val)
      (rootWithM a b c table rfl structureAt rfl cap zeros) (cuts one)
    return ⟨res.val, by
      simp only [center, C, hc', Bool.not_true, Bool.false_or]
      exact res.property⟩

def completeFast (a b : Nat) (one : Bool) : Bool :=
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.all (center a b one) (centerM a b one)
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b)).run {}).1.val

theorem complete_of_fast {a b : Nat} {one : Bool} (h : completeFast a b one = true) :
    complete a b one = true := by
  have hlist : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b).all (center a b one) = true :=
    ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.all (center a b one) (centerM a b one)
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b)).run {}).1.property.symm.trans h
  exact (Finset.checkAll_eq_true _ _).mpr fun c hc =>
    List.all_eq_true.mp hlist c (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList hc)

def swapSite : Site → Site
  | .inr (.inr d) => .inr (.inr !d)
  | v => v

def swapDeep (C : Finset Stars.B18Actual.TenStarGeometry.Tile) : Finset Stars.B18Actual.TenStarGeometry.Tile :=
  C.image (Finset.image swapSite)

def dihedralLabel (s : Fin 10) (refl : Bool) : Site → Site
  | .inr (.inl i) => shell (if refl then -i - s else i - s)
  | v => v

def dihedral (s : Fin 10) (refl : Bool) (C : Finset Stars.B18Actual.TenStarGeometry.Tile) : Finset Stars.B18Actual.TenStarGeometry.Tile :=
  C.image (Finset.image (dihedralLabel s refl))

def bestDihedral (C : Finset Stars.B18Actual.TenStarGeometry.Tile) : List (List Nat) :=
  ((List.finRange 10).flatMap fun s => [false, true].map fun r =>
    Planar.Mesh.B18Actual.RawMesh.rows (dihedral s r C)).foldl min (Planar.Mesh.B18Actual.RawMesh.rows C)

def scoreKey (C : Finset Stars.B18Actual.TenStarGeometry.Tile) : List (List Nat) :=
  bestDihedral C ++ Planar.Mesh.B18Actual.RawMesh.rows C

def orbitElem (C : Finset Stars.B18Actual.TenStarGeometry.Tile) (p : Fin 10 × Bool) : Finset Stars.B18Actual.TenStarGeometry.Tile :=
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.turn p.1 (if p.2 then swapDeep C else C)

theorem orbitElem_comp (C : Finset Stars.B18Actual.TenStarGeometry.Tile) (p q : Fin 10 × Bool) :
    orbitElem (orbitElem C p) q = orbitElem C (p.1 + q.1, xor p.2 q.2) := by
  have hcomm (s : Fin 10) (v : Site) :
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.label s (swapSite v) =
      swapSite (DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.label s v) := by
    rcases v with j | i | d <;> rfl
  have hinv (v : Site) : swapSite (swapSite v) = v := by
    rcases v with j | i | d
    · rfl
    · rfl
    · cases d <;> rfl
  have hswapTurn (s : Fin 10) (X : Finset Stars.B18Actual.TenStarGeometry.Tile) :
      swapDeep (DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.turn s X) =
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.turn s (swapDeep X) := by
    simp only [swapDeep, DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.turn, Finset.image_image]
    apply Finset.image_congr; intro f _
    dsimp only [Function.comp_apply]
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr; intro v _
    exact (hcomm s v).symm
  have hswapIdem (X : Finset Stars.B18Actual.TenStarGeometry.Tile) : swapDeep (swapDeep X) = X := by
    simp only [swapDeep, Finset.image_image]
    have hinner (f : Stars.B18Actual.TenStarGeometry.Tile) : (f.image swapSite).image swapSite = f := by
      rw [Finset.image_image]
      have hid : (swapSite ∘ swapSite) = id := funext hinv
      rw [hid, Finset.image_id]
    have houter : ((fun f : Stars.B18Actual.TenStarGeometry.Tile => f.image swapSite) ∘ (fun f => f.image swapSite)) = id :=
      funext hinner
    rw [houter, Finset.image_id]
  rcases p with ⟨s1, b1⟩
  rcases q with ⟨s2, b2⟩
  cases b1 <;> cases b2 <;> simp only [orbitElem, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true, hswapTurn, hswapIdem,
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.times]

def canonicalAt (a b : Nat) (C : Finset Stars.B18Actual.TenStarGeometry.Tile) : Bool :=
  if a = b then
    decide (∀ p : Fin 10 × Bool, scoreKey C ≤ scoreKey (orbitElem C p))
  else
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C

def centerFastM (a b : Nat) (one : Bool) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book Bool := do
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if !canonicalAt a b C then
    return true
  else
    let table := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.prepareFast c
    let cap := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.capWithPair (Caps.B18Actual.TenCapScore.limit a b C) table
    let zeros := Caps.B18Actual.TenCapEmpty.book a b C
    let di := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.degInfo C
    let gi := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.gateInfo C
    let si := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.sepInfo C
    let ei := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.emptyInfo zeros
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (fun t =>
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.killedFast a b c table)
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.testFast a b c table)
        di gi si ei true true cap t) (cuts one)

def completeFastScan (a b : Nat) (one : Bool) : Bool :=
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (centerFastM a b one)
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b)).run {}).1

/-- Run `centerFastM` on a contiguous slice `[lo, hi)` of `choiceList a b`. -/
def completeFastScanSlice (a b : Nat) (one : Bool) (lo hi : Nat) : Bool :=
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (centerFastM a b one)
    (((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b).drop lo).take (hi - lo))).run {}).1

/-- Run `centerFastM` on a contiguous tag slice `[tlo, thi)` of `cuts one`. -/
def centerFastTagM (a b : Nat) (one : Bool) (tlo thi : Nat)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book Bool := do
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if !canonicalAt a b C then
    return true
  else
    let table := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.prepareFast c
    let cap := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.capWithPair (Caps.B18Actual.TenCapScore.limit a b C) table
    let zeros := Caps.B18Actual.TenCapEmpty.book a b C
    let di := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.degInfo C
    let gi := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.gateInfo C
    let si := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.sepInfo C
    let ei := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.emptyInfo zeros
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (fun t =>
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.killedFast a b c table)
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.testFast a b c table)
        di gi si ei true true cap t) (((cuts one).drop tlo).take (thi - tlo))

/-- Run `centerFastTagM` on a center slice `[lo, hi)` and tag slice `[tlo, thi)`. -/
def completeFastScanTagSlice (a b : Nat) (one : Bool) (lo hi tlo thi : Nat) : Bool :=
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (centerFastTagM a b one tlo thi)
    (((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b).drop lo).take (hi - lo))).run {}).1

/-- Run `centerFastM` (`one = false`) restricted to rings whose first step satisfies `hlo ≤ headD 0 < hhi`. -/
def centerFastHeadM (a b hlo hhi : Nat)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book Bool := do
  let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if !canonicalAt a b C then
    return true
  else
    let table := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.prepareFast c
    let cap := DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.capWithPair (Caps.B18Actual.TenCapScore.limit a b C) table
    let zeros := Caps.B18Actual.TenCapEmpty.book a b C
    let di := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.degInfo C
    let gi := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.gateInfo C
    let si := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.sepInfo C
    let ei := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.emptyInfo zeros
    let inRange : DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.Ring → Bool := fun r =>
      Nat.ble hlo (r.steps.headD 0) && Nat.ble (r.steps.headD 0 + 1) hhi
    let buyHead : DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.Ring → Bool := fun r =>
      !(inRange r) || DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.killedFast a b c table r
    let testHead : (r : DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart.Ring) →
        StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book
          (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Computed (buyHead r)) := fun r =>
      match h : inRange r with
      | true => do
        let ok ← DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.testFast a b c table r
        return ⟨ok.val, by simp only [buyHead, h, Bool.not_true, Bool.false_or]; exact ok.property⟩
      | false =>
        return ⟨true, by simp only [buyHead, h, Bool.not_false, Bool.true_or]⟩
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (fun t =>
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.evalFast
        buyHead testHead di gi si ei true true cap t) (cuts false)

/-- Run `centerFastHeadM` on `[lo, hi)` of `choiceList a b` and `[hlo, hhi)` on `steps.headD 0`. -/
def completeFastScanHeadSlice (a b lo hi hlo hhi : Nat) : Bool :=
  ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM (centerFastHeadM a b hlo hhi)
    (((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList a b).drop lo).take (hi - lo))).run {}).1

/-- Computable O(k) interval coverage check for `[0, n)`. -/
def intervalsCover (n : Nat) (rs : List (Nat × Nat)) : Bool :=
  Nat.ble n (rs.foldl (fun cur r => if Nat.ble r.1 cur && Nat.ble (cur + 1) r.2 then r.2 else cur) 0)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram

include hb in
theorem exclude_of_complete (hm : M.diagram.m=30) (one : Bool) (count : ears D=if one then 1 else 0)
    (checked : complete T.a T.b one=true) : False:=by
  obtain ⟨U,lo,hi,c,on,src,least,words,tag,legal⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.from_remaining M T hm hb
  let ring:=Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
  have selected:U.tag.isSome=one:=by
    cases e:U.tag with
    | none=>
      have zero:=U.tag_ear.mp e
      cases one <;> simp_all
    | some v=>
      have positive:ears D≠0:=fun h=>by have bad:=U.tag_ear.mpr h;rw [e] at bad;contradiction
      cases one <;> simp_all
  obtain ⟨len,_,small⟩:=Planar.B18Actual.MeasuredRing.budget M U.P U.ten U.whole hb hm U.ears_max U.tag
  have chosen:=mem_cuts ring.steps U.tag len small tag
  rw [selected] at chosen
  rw [←lo,←hi] at checked
  have paid: center U.a U.b one c=true:=(Finset.checkAll_eq_true _ _).mp checked c on
  have all:(cuts one).all (fun t=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.root U.a U.b c t).val)=true:=by
    simpa only [center,DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.root,least,Bool.not_true,Bool.false_or] using paid
  exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.closed_at M U hm hb c src words tag legal (List.all_eq_true.mp all U.tag chosen)

def swapRemaining (hb : M.diagram.B = 18) (hm : M.diagram.m = 30) (heq : T.a = T.b) :
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M := by
  have pair' : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center = {T.y, T.x} :=
    T.pair.trans (Finset.pair_comm T.x T.y)
  have edge' : VoronoiAdjacent M.diagram.center T.y T.x := T.edge.symm
  have chooseTag := DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.original_with_port M T.P T.ten T.whole hb T.y T.x hm pair' edge' T.ears_max
  have tag := Classical.choose_spec chooseTag
  have quad : (Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M T.P T.ten T.y T.x)).card ≤ 1 := by
    by_contra! h
    exact Caps.Quad.B18Actual.QuadExit.eighteen M T.P T.whole T.ten hm hb pair' edge' (by omega)
  exact ⟨T.P, T.ten, T.whole, T.y, T.x, T.distinct.symm, pair', edge', T.a, T.b, T.positive, T.ordered, T.upper,
    T.high_degree.trans (by rw [heq]), T.low_degree.trans (by rw [heq]), T.hats, T.ears_max, T.degree_ok, T.score_ok, quad,
    chooseTag.choose, tag.2.1, tag.1, tag.2.2.1, tag.2.2.2⟩

theorem swapped (hb : M.diagram.B = 18) (hm : M.diagram.m = 30) (heq : T.a = T.b) :
    let T' := swapRemaining M T hb hm heq
    swapDeep (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) =
      Caps.B18Actual.CapBalanced.originalCenter M T'.P T'.ten T'.x T'.y := by
  let T' := swapRemaining M T hb hm heq
  let I := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y
  let I' := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T'.P T'.ten hb T'.x T'.y
  have names (z : Fin 10 ⊕ Bool) : I' (swapSite (.inr z)) = I (.inr z) := by
    rcases z with j | d
    · rfl
    · cases d <;> rfl
  apply Finset.image_injective (Finset.image_injective (Planar.Mesh.B18Actual.RawMesh.inj M T'.P T'.ten hb T'.x T'.y T'.pair T'.edge))
  rw [Joined.B18Actual.TenJoined.total_center M T' hb hm, ← Joined.B18Actual.TenJoined.total_center M T hb hm]
  simp only [swapDeep, Finset.image_image]
  apply Finset.image_congr; intro t ht
  dsimp only [Function.comp_apply]
  rw [Finset.image_image]
  apply Finset.image_congr; intro v hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
  exact names z

theorem from_remaining_canonicalAt (hm : M.diagram.m = 30) (hb : M.diagram.B = 18) :
    ∃ U : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M, U.a = T.a ∧ U.b = T.b ∧
      ∃ c ∈ DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices U.a U.b,
        let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
        let R := Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
        C = Caps.B18Actual.CapBalanced.originalCenter M U.P U.ten U.x U.y ∧ canonicalAt U.a U.b C = true ∧
        R.steps ∈ Scalar.B18Actual.TenScalarDomain.widths 10 18 ∧ U.tag ∈ Scalar.B18Actual.TenScalarDomain.tags R.steps ∧
        DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.possible U.a U.b c R = true := by
  by_cases heq : T.a = T.b
  · let C := Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
    let key := fun p : Fin 10 × Bool => scoreKey (orbitElem C p)
    obtain ⟨⟨s, b⟩, _, least⟩ := Finset.univ.exists_min_image key Finset.univ_nonempty
    cases b with
    | false =>
      let U := DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.reroot M T hb hm s
      have hCU : orbitElem C (s, false) = Caps.B18Actual.CapBalanced.originalCenter M U.P U.ten U.x U.y :=
        DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.rotated M T hb hm s
      obtain ⟨c, on, id, domain, tag, legal⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.original M U hb hm
      refine ⟨U, rfl, rfl, c, on, id, ?_, domain, tag, legal⟩
      have hUeq : U.a = U.b := heq
      simp only [canonicalAt, hUeq, ↓reduceIte]
      apply decide_eq_true
      intro q
      rw [id, ← hCU, orbitElem_comp]
      exact least (s + q.1, xor false q.2) (Finset.mem_univ _)
    | true =>
      let T1 := swapRemaining M T hb hm heq
      let U := DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.reroot M T1 hb hm s
      have hC1 : swapDeep C = Caps.B18Actual.CapBalanced.originalCenter M T1.P T1.ten T1.x T1.y :=
        swapped M T hb hm heq
      have hCU : orbitElem C (s, true) = Caps.B18Actual.CapBalanced.originalCenter M U.P U.ten U.x U.y := by
        change DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.turn s (swapDeep C) = _
        rw [hC1]
        exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.rotated M T1 hb hm s
      obtain ⟨c, on, id, domain, tag, legal⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenRouting.original M U hb hm
      refine ⟨U, rfl, rfl, c, on, id, ?_, domain, tag, legal⟩
      have hUeq : U.a = U.b := heq
      simp only [canonicalAt, hUeq, ↓reduceIte]
      apply decide_eq_true
      intro q
      rw [id, ← hCU, orbitElem_comp]
      exact least (s + q.1, xor true q.2) (Finset.mem_univ _)
  · obtain ⟨U, ha, hb', c, on, id, canon, domain, tag, legal⟩ :=
      DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.from_remaining M T hm hb
    refine ⟨U, ha, hb', c, on, id, ?_, domain, tag, legal⟩
    have hne : U.a ≠ U.b := by rw [ha, hb']; exact heq
    simp only [canonicalAt, hne, ↓reduceIte, canon]

include hb in
theorem exclude_of_completeFastScan (hm : M.diagram.m = 30) (one : Bool) (count : ears D = if one then 1 else 0)
    (checked : completeFastScan T.a T.b one = true) : False := by
  obtain ⟨U, lo, hi, c, on, src, least, words, tag, legal⟩ := from_remaining_canonicalAt M T hm hb
  let ring := Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
  have selected : U.tag.isSome = one := by
    cases e : U.tag with
    | none =>
      have zero := U.tag_ear.mp e
      cases one <;> simp_all
    | some v =>
      have positive : ears D ≠ 0 := fun h => by have bad := U.tag_ear.mpr h; rw [e] at bad; cases bad
      cases one <;> simp_all
  obtain ⟨len, _, small⟩ := Planar.B18Actual.MeasuredRing.budget M U.P U.ten U.whole hb hm U.ears_max U.tag
  have chosen := mem_cuts ring.steps U.tag len small tag
  rw [selected] at chosen
  rw [← lo, ← hi] at checked
  obtain ⟨bk1, hcenter⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem
    (centerFastM U.a U.b one) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList U.a U.b) {} checked
    c (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList on)
  unfold centerFastM at hcenter
  dsimp only at hcenter
  rw [least, Bool.not_true, ite_eq_right (by decide : ¬(false = true))] at hcenter
  obtain ⟨bk2, htagRun⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem _ (cuts one) bk1 hcenter U.tag chosen
  exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.closed_at_fast M U hm hb c src words tag legal bk2 htagRun

private theorem mem_take_drop {α : Type*} (xs : List α) (lo hi idx : Nat)
    (hidx : idx < xs.length) (hlo : lo ≤ idx) (hhi : idx < hi) :
    xs[idx]'hidx ∈ (xs.drop lo).take (hi - lo) := by
  have hlt2 : idx - lo < ((xs.drop lo).take (hi - lo)).length := by
    rw [List.length_take, List.length_drop]; omega
  have heq : ((xs.drop lo).take (hi - lo))[idx - lo]'hlt2 = xs[idx]'hidx := by
    rw [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← heq]
  exact List.getElem_mem hlt2

include hb in
theorem exclude_of_completeFastScanSlices (hm : M.diagram.m = 30) (one : Bool) (count : ears D = if one then 1 else 0)
    (ranges : List (Nat × Nat))
    (hcover : ∀ i < (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList T.a T.b).length,
      ∃ r ∈ ranges, r.1 ≤ i ∧ i < r.2)
    (hchecked : ∀ r ∈ ranges, completeFastScanSlice T.a T.b one r.1 r.2 = true) : False := by
  obtain ⟨U, lo, hi, c, on, src, least, words, tag, legal⟩ := from_remaining_canonicalAt M T hm hb
  let ring := Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
  have selected : U.tag.isSome = one := by
    cases e : U.tag with
    | none =>
      have zero := U.tag_ear.mp e
      cases one <;> simp_all
    | some v =>
      have positive : ears D ≠ 0 := fun h => by have bad := U.tag_ear.mpr h; rw [e] at bad; cases bad
      cases one <;> simp_all
  obtain ⟨len, _, small⟩ := Planar.B18Actual.MeasuredRing.budget M U.P U.ten U.whole hb hm U.ears_max U.tag
  have chosen := mem_cuts ring.steps U.tag len small tag
  rw [selected] at chosen
  rw [← lo, ← hi] at hcover hchecked
  have hmem := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList on
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨rng, hrng, hlo, hhi⟩ := hcover idx hidx
  have hmemSlice : c ∈ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList U.a U.b).drop rng.1).take (rng.2 - rng.1) := by
    rw [← hget]
    exact mem_take_drop _ rng.1 rng.2 idx hidx hlo hhi
  obtain ⟨bk1, hcenter⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem
    (centerFastM U.a U.b one) _ {} (hchecked rng hrng) c hmemSlice
  unfold centerFastM at hcenter
  dsimp only at hcenter
  rw [least, Bool.not_true, ite_eq_right (by decide : ¬(false = true))] at hcenter
  obtain ⟨bk2, htagRun⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem _ (cuts one) bk1 hcenter U.tag chosen
  exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.closed_at_fast M U hm hb c src words tag legal bk2 htagRun

private theorem mem_foldl_cover (rs : List (Nat × Nat)) (cur i : Nat) (hcur : cur ≤ i)
    (hlt : i < rs.foldl (fun c r => if Nat.ble r.1 c && Nat.ble (c + 1) r.2 then r.2 else c) cur) :
    ∃ r ∈ rs, r.1 ≤ i ∧ i < r.2 := by
  induction rs generalizing cur with
  | nil => simp only [List.foldl_nil] at hlt; omega
  | cons r rest ih =>
    simp only [List.foldl_cons] at hlt
    cases h : Nat.ble r.1 cur && Nat.ble (cur + 1) r.2 with
    | true =>
      simp only [h, ↓reduceIte] at hlt
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have hr1 : r.1 ≤ cur := Nat.le_of_ble_eq_true h1
      by_cases hi : i < r.2
      · exact ⟨r, List.mem_cons_self .., le_trans hr1 hcur, hi⟩
      · obtain ⟨r', hr', ha, hb⟩ := ih r.2 (by omega) hlt
        exact ⟨r', List.mem_cons_of_mem _ hr', ha, hb⟩
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hlt
      obtain ⟨r', hr', ha, hb⟩ := ih cur hcur hlt
      exact ⟨r', List.mem_cons_of_mem _ hr', ha, hb⟩

theorem intervalsCover_sound {n : Nat} {rs : List (Nat × Nat)} (h : intervalsCover n rs = true)
    {i : Nat} (hi : i < n) : ∃ r ∈ rs, r.1 ≤ i ∧ i < r.2 :=
  mem_foldl_cover rs 0 i (Nat.zero_le i) (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true h))

include hb in
theorem exclude_of_completeFastScanTagSlices (hm : M.diagram.m = 30) (one : Bool) (count : ears D = if one then 1 else 0)
    (blocks : List ((Nat × Nat) × List (Nat × Nat)))
    (hcover : intervalsCover (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList T.a T.b).length
      (blocks.map Prod.fst) = true)
    (htags : blocks.all (fun blk => intervalsCover (cuts one).length blk.2) = true)
    (hchecked : ∀ blk ∈ blocks, ∀ tr ∈ blk.2,
      completeFastScanTagSlice T.a T.b one blk.1.1 blk.1.2 tr.1 tr.2 = true) : False := by
  obtain ⟨U, lo, hi, c, on, src, least, words, tag, legal⟩ := from_remaining_canonicalAt M T hm hb
  let ring := Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
  have selected : U.tag.isSome = one := by
    cases e : U.tag with
    | none =>
      have zero := U.tag_ear.mp e
      cases one <;> simp_all
    | some v =>
      have positive : ears D ≠ 0 := fun h => by have bad := U.tag_ear.mpr h; rw [e] at bad; cases bad
      cases one <;> simp_all
  obtain ⟨len, _, small⟩ := Planar.B18Actual.MeasuredRing.budget M U.P U.ten U.whole hb hm U.ears_max U.tag
  have chosen := mem_cuts ring.steps U.tag len small tag
  rw [selected] at chosen
  rw [← lo, ← hi] at hcover hchecked
  have hmem := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList on
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨cr, hcr, hlo, hhi⟩ := intervalsCover_sound hcover hidx
  obtain ⟨blk, hblk, hblkEq⟩ := List.mem_map.mp hcr
  have hblk_tags : intervalsCover (cuts one).length blk.2 = true := List.all_eq_true.mp htags blk hblk
  obtain ⟨tidx, htidx, htget⟩ := List.mem_iff_getElem.mp chosen
  obtain ⟨tr, htr, htlo, hthi⟩ := intervalsCover_sound hblk_tags htidx
  have hmemSlice : c ∈ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList U.a U.b).drop blk.1.1).take (blk.1.2 - blk.1.1) := by
    rw [← hget]
    exact mem_take_drop _ blk.1.1 blk.1.2 idx hidx (hblkEq ▸ hlo) (hblkEq ▸ hhi)
  have hmemTag : U.tag ∈ ((cuts one).drop tr.1).take (tr.2 - tr.1) := by
    rw [← htget]
    exact mem_take_drop _ tr.1 tr.2 tidx htidx htlo hthi
  obtain ⟨bk1, hcenter⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem
    (centerFastTagM U.a U.b one tr.1 tr.2) _ {} (hchecked blk hblk tr htr) c hmemSlice
  unfold centerFastTagM at hcenter
  dsimp only at hcenter
  rw [least, Bool.not_true, ite_eq_right (by decide : ¬(false = true))] at hcenter
  obtain ⟨bk2, htagRun⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem _ _ bk1 hcenter U.tag hmemTag
  exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.closed_at_fast M U hm hb c src words tag legal bk2 htagRun

include hb in
theorem exclude_of_completeFastScanHeadSlices (hm : M.diagram.m = 30) (count : ears D = 0)
    (blocks : List ((Nat × Nat) × List (Nat × Nat)))
    (hcover : intervalsCover (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList T.a T.b).length
      (blocks.map Prod.fst) = true)
    (hheads : blocks.all (fun blk => intervalsCover 19 blk.2) = true)
    (hchecked : ∀ blk ∈ blocks, ∀ hr ∈ blk.2,
      completeFastScanHeadSlice T.a T.b blk.1.1 blk.1.2 hr.1 hr.2 = true) : False := by
  obtain ⟨U, lo, hi, c, on, src, least, words, tag, legal⟩ := from_remaining_canonicalAt M T hm hb
  let ring := Planar.B18Actual.MeasuredRing.measured (originalWord M U.P U.ten U.whole) U.tag
  have hnone : U.tag = none := U.tag_ear.mpr count
  obtain ⟨len, sum, small⟩ := Planar.B18Actual.MeasuredRing.budget M U.P U.ten U.whole hb hm U.ears_max U.tag
  have chosen : U.tag ∈ cuts false := by simp [hnone, cuts]
  have hhead_lt : ring.steps.headD 0 < 19 := by
    cases hsteps : ring.steps with
    | nil =>
      have len' : ([] : List Nat).length = 10 := hsteps ▸ len
      cases len'
    | cons x xs =>
      have sum' : (x :: xs).sum = 18 := hsteps ▸ sum
      simp only [List.sum_cons] at sum'
      simp only [List.headD_cons]
      omega
  rw [← lo, ← hi] at hcover hchecked
  have hmem := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList on
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨cr, hcr, hlo, hhi⟩ := intervalsCover_sound hcover hidx
  obtain ⟨blk, hblk, hblkEq⟩ := List.mem_map.mp hcr
  have hblk_heads : intervalsCover 19 blk.2 = true := List.all_eq_true.mp hheads blk hblk
  obtain ⟨hr, hhr, hhlo, hhhi⟩ := intervalsCover_sound hblk_heads hhead_lt
  have hmemSlice : c ∈ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList U.a U.b).drop blk.1.1).take (blk.1.2 - blk.1.1) := by
    rw [← hget]
    exact mem_take_drop _ blk.1.1 blk.1.2 idx hidx (hblkEq ▸ hlo) (hblkEq ▸ hhi)
  obtain ⟨bk1, hcenter⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem
    (centerFastHeadM U.a U.b hr.1 hr.2) _ {} (hchecked blk hblk hr hhr) c hmemSlice
  unfold centerFastHeadM at hcenter
  dsimp only at hcenter
  rw [least, Bool.not_true, ite_eq_right (by decide : ¬(false = true))] at hcenter
  obtain ⟨bk2, htagRun⟩ := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastScan.allM_mem _ (cuts false) bk1 hcenter U.tag chosen
  have hin : (Nat.ble hr.1 (ring.steps.headD 0) && Nat.ble (ring.steps.headD 0 + 1) hr.2) = true := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨Nat.ble_eq.mpr hhlo, Nat.ble_eq.mpr hhhi⟩
  exact DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.closed_at_fast_with M U hm hb c src words tag legal
    _ _ (fun hbuy => by
      change (!(Nat.ble hr.1 (ring.steps.headD 0) && Nat.ble (ring.steps.headD 0 + 1) hr.2) ||
        DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.killedFast U.a U.b c
          (DiskCovering.N30.Lower.B18.K10.B18Actual.TenLayerTrial.prepareFast c) ring) = true at hbuy
      rw [hin, Bool.not_true, Bool.false_or] at hbuy
      exact hbuy) bk2 htagRun

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenChambers
