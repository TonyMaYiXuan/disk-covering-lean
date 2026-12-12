module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.RingDomain
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
meta import DiskCovering.N28.Lower.B16.LowDegree.RingDomain
meta import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SinglePaid
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing Classification.AnnularReading B15.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
open scoped BigOperators

def extra (w : List Nat) (a : Nat) : Charge → Bool
  | .upperArea arcs _ cap => let t : ℚ := (a:ℚ)/1000
    decide ((arcs=cycle 16 16 ∧ cap=38*triangleCap-t) ∨
      (arcs=cycle 32 w.length ∧ cap=(22-(w.length:ℚ))*triangleCap-t) ∨
      (arcs=bandArcs (recSite w) ∧ cap=22*triangleCap-t))
  | _ => false

def probe (r : Row) (a : Nat) : Option (List Nat × Nat) := do
  let suffix:=DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("nd"++toString a)
  let modulus:=256^(2+(toString a).length)
  let stem:=r.key/modulus
  if r.key%modulus≠suffix ∨ stem/256^11≠DiskCovering.N28.Lower.Energy.Area.BandWords.ascii "single:" then none else
    let w:=List.ofFn fun j : Fin 11 => stem/256^(10-j.val)%256-48
    if coversSlots w && r.charges.all (fun q => allowed w q || extra w a q) then some (w,a) else none

def steps : List Nat := [735,1196,1474]
def found (r : Row) := steps.filterMap (probe r)
def anchors := DiskCovering.N28.Lower.B16.LowDegree.Marked11.blocks.flatMap (fun b => b.2.rows.flatMap found)

private theorem rawAscii_eq (s : String) : Lower.NativeKernel.rawAscii s = DiskCovering.N28.Lower.Energy.Area.BandWords.ascii s := rfl

private theorem all_congr {α : Type*} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private theorem bne_or_bne_eq {x a y b : Nat} :
    (x != a || y != b) = decide (x ≠ a ∨ y ≠ b) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, bne_iff_ne]

private theorem rawExtra_eq (w : List Nat) (hwlen : w.length = 11) (a : Nat)
    (q : Lower.NativeKernel.RawCharge) :
    (match q with
      | .upperArea arcs _ cn cd =>
        (arcs == Lower.NativeKernel.rawCycle 16 16 &&
          Lower.NativeKernel.rawRatEq cn cd (38 * 129903810568 - (a : Int) * 100000000) 100000000000) ||
        (arcs == Lower.NativeKernel.rawCycle 32 11 &&
          Lower.NativeKernel.rawRatEq cn cd (11 * 129903810568 - (a : Int) * 100000000) 100000000000) ||
        (arcs == Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w) &&
          Lower.NativeKernel.rawRatEq cn cd (22 * 129903810568 - (a : Int) * 100000000) 100000000000)
      | _ => false) = extra w a (fromRawCharge q) := by
  cases q with
  | upperArea arcs _ cn cd =>
    rw [Bool.eq_iff_iff]
    unfold extra fromRawCharge
    simp only [Bool.or_eq_true, Bool.and_eq_true, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawArcs_beq_iff,
      DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCycle_eq, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawBandArcs_eq,
      DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000),
      decide_eq_true_eq, hwlen]
    have h1 : (((38 * 129903810568 - (a : Int) * 100000000 : Int) : ℚ) / (100000000000 : Nat)) =
        38 * triangleCap - (a : ℚ) / 1000 := by
      unfold triangleCap; push_cast; ring
    have h2 : (((11 * 129903810568 - (a : Int) * 100000000 : Int) : ℚ) / (100000000000 : Nat)) =
        (22 - ((11 : Nat) : ℚ)) * triangleCap - (a : ℚ) / 1000 := by
      unfold triangleCap; push_cast; ring
    have h3 : (((22 * 129903810568 - (a : Int) * 100000000 : Int) : ℚ) / (100000000000 : Nat)) =
        22 * triangleCap - (a : ℚ) / 1000 := by
      unfold triangleCap; push_cast; ring
    rw [h1, h2, h3]
    tauto
  | _ => rfl

private theorem rawSinglePaidProbe_eq (r : Lower.NativeKernel.RawPriceRow) (a : Nat) :
    Lower.NativeKernel.rawSinglePaidProbe (Lower.NativeKernel.rawCycle 0 16)
      (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 11) r a =
    probe (fromRawPriceRow r) a := by
  unfold Lower.NativeKernel.rawSinglePaidProbe probe
  have hrk : (fromRawPriceRow r).key = r.key := rfl
  rw [hrk]
  simp only [rawAscii_eq]
  rw [bne_or_bne_eq]
  by_cases hcond : r.key % 256 ^ (2 + (toString a).length) ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("nd" ++ toString a) ∨
      r.key / 256 ^ (2 + (toString a).length) / 256 ^ 11 ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii "single:"
  · rw [ite_eq_left (decide_eq_true hcond), ite_eq_left hcond]
  · rw [decide_eq_false hcond, ite_eq_right hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hw : ((List.range 11).map fun j => r.key / 256 ^ (2 + (toString a).length) / 256 ^ (10 - j) % 256 - 48) =
        List.ofFn (fun j : Fin 11 => r.key / 256 ^ (2 + (toString a).length) / 256 ^ (10 - j.val) % 256 - 48) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hw]
    set w := List.ofFn (fun j : Fin 11 => r.key / 256 ^ (2 + (toString a).length) / 256 ^ (10 - j.val) % 256 - 48)
    have hwlen : w.length = 11 := by simp [w]
    have hcov : Lower.NativeKernel.rawCoversSlots w (Lower.NativeKernel.rawSlots w) = coversSlots w :=
      DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCoversSlots_eq w
    rw [hcov]
    cases hcs : coversSlots w
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      change (if r.charges.all _ = true then some (w, a) else none) =
        if (r.charges.map fromRawCharge).all (fun q => allowed w q || extra w a q) then some (w, a) else none
      rw [List.all_map]
      have hall : r.charges.all (fun q =>
          Lower.NativeKernel.rawMarkedAllowed 11 (Lower.NativeKernel.rawCycle 0 16)
            (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 11)
            (Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w))
            (Lower.NativeKernel.rawWeakFaces w)
            (Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w)) q ||
          match q with
          | .upperArea arcs _ cn cd =>
            (arcs == Lower.NativeKernel.rawCycle 16 16 &&
              Lower.NativeKernel.rawRatEq cn cd (38 * 129903810568 - (a : Int) * 100000000) 100000000000) ||
            (arcs == Lower.NativeKernel.rawCycle 32 11 &&
              Lower.NativeKernel.rawRatEq cn cd (11 * 129903810568 - (a : Int) * 100000000) 100000000000) ||
            (arcs == Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w) &&
              Lower.NativeKernel.rawRatEq cn cd (22 * 129903810568 - (a : Int) * 100000000) 100000000000)
          | _ => false) =
          r.charges.all ((fun q => allowed w q || extra w a q) ∘ fromRawCharge) := by
        apply all_congr
        intro q _
        have hma : Lower.NativeKernel.rawMarkedAllowed 11 (Lower.NativeKernel.rawCycle 0 16)
            (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 11)
            (Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w))
            (Lower.NativeKernel.rawWeakFaces w)
            (Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w)) q =
            allowed w (fromRawCharge q) := by
          simpa only [hwlen] using DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawMarkedAllowed_eq w q
        rw [hma, rawExtra_eq w hwlen a q]
        rfl
      exact congrArg (fun b => if b = true then some (w, a) else none) hall

@[no_expose] def anchorsFast : List (List Nat × Nat) :=
  DiskCovering.N28.Lower.B16.LowDegree.Marked11.blocks.flatMap fun b =>
    if b.1.any (fun key => steps.any fun a =>
        let suffix := DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("nd" ++ toString a)
        let modulus := 256 ^ (2 + (toString a).length)
        let stem := key / modulus
        !(key % modulus ≠ suffix ∨ stem / 256 ^ 11 ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii "single:")) then
      match Lower.NativeKernel.filterSinglePaidPayload b.2.code.size b.2.code.encoded with
      | some res => res
      | none => b.2.rows.flatMap found
    else []

@[csimp] theorem anchors_eq_fast : @anchors = @anchorsFast := by
  unfold anchors anchorsFast
  apply List.flatMap_congr
  intro b _
  by_cases hkey : b.1.any (fun key => steps.any fun a =>
      let suffix := DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("nd" ++ toString a)
      let modulus := 256 ^ (2 + (toString a).length)
      let stem := key / modulus
      !(key % modulus ≠ suffix ∨ stem / 256 ^ 11 ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii "single:")) = true
  · rw [ite_eq_left hkey]
    cases hfp : Lower.NativeKernel.filterSinglePaidPayload b.2.code.size b.2.code.encoded with
    | none => rfl
    | some res =>
      dsimp only
      unfold Lower.NativeKernel.filterSinglePaidPayload at hfp
      cases hv : Lower.NativeKernel.decodeCompact b.2.code.size b.2.code.encoded with
      | none => simp [hv] at hfp
      | some values =>
        rw [hv] at hfp
        dsimp only [bind, Option.bind] at hfp
        by_cases hneg : values.getD 0 0 = -1
        · have hnegb : (values.getD 0 0 != -1) = false := by simp [hneg]
          rw [hnegb] at hfp
          rw [ite_eq_right (by simp)] at hfp
          cases hrows : Lower.NativeKernel.decodeRawPriceRows values with
          | none => simp [hrows] at hfp
          | some rawRows =>
            rw [hrows] at hfp
            simp only [Option.some.injEq] at hfp
            subst res
            obtain ⟨rs0, hrs0⟩ := Option.isSome_iff_exists.mp b.2.valid
            have hbrow : b.2.rows = rs0 := by rw [b.2.rows_eq, hrs0]; rfl
            have hdec : DiskCovering.N28.Lower.Energy.Area.Network.decode b.2.code = some b.2.rows := hbrow ▸ hrs0
            obtain ⟨rawRows', hraw', hmap⟩ := DiskCovering.N28.Lower.Energy.Area.Network.decode_raw_of_decoded hdec hv hneg
            rw [hrows] at hraw'
            cases hraw'
            rw [hmap, List.flatMap_map]
            apply List.flatMap_congr
            intro r _
            unfold found
            apply List.filterMap_congr
            intro a _
            exact (rawSinglePaidProbe_eq r a).symm
        · have hne : (values.getD 0 0 != -1) = true := bne_iff_ne.mpr hneg
          rw [hne] at hfp
          simp at hfp
  · rw [ite_eq_right hkey]
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    have hmem : r.key ∈ b.1 := by
      rw [← b.2.keys_eq]
      exact List.mem_map_of_mem hr
    have hno : ∀ a ∈ steps,
        r.key % 256 ^ (2 + (toString a).length) ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("nd" ++ toString a) ∨
        r.key / 256 ^ (2 + (toString a).length) / 256 ^ 11 ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii "single:" := by
      intro a ha
      by_contra hbad
      have hbadb : !(decide (r.key % 256 ^ (2 + (toString a).length) ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("nd" ++ toString a) ∨
          r.key / 256 ^ (2 + (toString a).length) / 256 ^ 11 ≠ DiskCovering.N28.Lower.Energy.Area.BandWords.ascii "single:")) = true := by
        rw [decide_eq_false hbad]
        rfl
      exact hkey (List.any_eq_true.mpr ⟨r.key, hmem, List.any_eq_true.mpr ⟨a, ha, hbadb⟩⟩)
    unfold found
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    unfold probe
    dsimp only
    exact ite_eq_left (hno a ha)

theorem count : anchors.length=54 := by native_decide

noncomputable section
open scoped Classical

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

private theorem extra_physical {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev)
    (H : Classification.AnnularReading.Faces A S O) (hk : k≤11) (h16 : C.count=16)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (hu : σ≤upperRadius)
    (hp : PrivateWitnesses d σ) (n : Nat) (hmax : n≤2357) {z : Fin 28} (hz : z∈deepSites d)
    (hmin : n≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.amount (neighbors d z).card) (sw : coversSlots (Classification.AnnularReading.word A S)=true)
    {q : Charge} (valid : extra (Classification.AnnularReading.word A S) n q=true) : q.Physical (layout S O H h16 hk).point := by
  let w:=Classification.AnnularReading.word A S
  let T:=layout S O H h16 hk
  let p:=fun j => reflected rev (d (C.owner (O.map j)))
  let s:=fun j => reflected T.reverse (d (A.rim.vertex (T.shell.map j)))
  let v:ℚ:=(n:ℚ)/1000
  have owner (j : Fin 16) : T.point (own j)=p j := T.owner j
  have tip' (j : Fin 16) : T.point (recSite w j)=reflected rev (d (tip A (O.edge j))) := by
    let t:=slot w j
    have hh := checkedSlots sw j
    have read : A.rim.vertex (T.shell.map ⟨t.1,hh.1⟩) = tip A (O.edge j) := by
      change A.rim.vertex ((UnmarkedRing.Reading.castSource (Classification.AnnularReading.word_length A S) S).map _) = _
      rw [cast_map]
      exact receiver S O H sw j
    exact (T.shellSite ⟨t.1,hh.1⟩).trans (congrArg (fun x => reflected rev (d x)) read)
  have own_area : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 16 16) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C := by
    rw [UnmarkedRing.Layout.cycle_points T.point p (fun i => owner i),area_read O (fun j => d (C.owner j))]
    simp only [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea,(boundary_next_eq_finRotate C)]
  have shell_area : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 w.length) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.shellArea A := by
    rw [UnmarkedRing.Layout.cycle_points T.point s T.shellSite]
    change ((∑ i, cross (reflected T.reverse (d (A.rim.vertex (T.shell.map i))))
      (reflected T.reverse (d (A.rim.vertex (T.shell.map (finRotate (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.w S).length i))))))/2) = _
    rw [area_read T.shell (fun j => d (A.rim.vertex j))]
    rfl
  have rem : DiskCovering.N28.Lower.Energy.Area.Network.area (bandArcs (recSite w)) T.point=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C-∑ a,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A a) := by
    rw [band_area,own_area]
    simp_rw [owner,tip']
    change _-(∑ j,shoelace (reflected rev (d (C.owner (O.map j)))) (reflected rev (d (C.owner (O.map (finRotate 16 j)))))
      (reflected rev (d (tip A (O.edge j)))))=_
    simp_rw [reflected_face A O,←edgePerm_apply O]
    rw [(edgePerm O).sum_comp (fun a => Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A a))]
  obtain ⟨o₁,o₂,o₃⟩:=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.budgets A h16 Q ho hu hp hz (q:=v) (by dsimp [v]; gcongr)
    (by dsimp [v]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmax) (by norm_num))
  cases q <;> simp only [extra,Bool.false_eq_true] at valid
  case upperArea arcs price cap =>
    rcases of_decide_eq_true valid with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 16 16) T.point≤_
      rw [own_area]
      change DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C ≤ ((38 * triangleCap - v : ℚ) : ℝ) * upperRadius^2
      push_cast
      exact o₁
    · change DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 32 w.length) T.point≤_
      have hsz : w.length=A.rim.size := (Classification.AnnularReading.word_length A S).trans
        (by simpa using Fintype.card_congr S.map)
      rw [shell_area,hsz]
      change DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.shellArea A ≤ ((((22:ℚ) - A.rim.size)*triangleCap - v : ℚ) : ℝ) * upperRadius^2
      push_cast
      exact o₂
    · change DiskCovering.N28.Lower.Energy.Area.Network.area (bandArcs (recSite w)) T.point≤_
      rw [rem]
      change _ ≤ ((22 * triangleCap - v : ℚ) : ℝ) * upperRadius^2
      push_cast
      exact o₃

theorem banned {rev : Bool} (S : Reading 11 A.rim.size rev) (h16 : C.count=16)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius)
    (hu : σ≤upperRadius) (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    {z : Fin 28} (hz : z∈deepSites d) (n : Nat) (hm : n≤DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.amount (neighbors d z).card)
    (hit : (Classification.AnnularReading.word A S,n)∈anchors) : False := by
  obtain ⟨b,_,br⟩ := List.mem_flatMap.mp hit
  obtain ⟨r,hr,ir⟩ := List.mem_flatMap.mp br
  unfold found at ir
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp ir
  have fits (ww : List Nat) (h : some (ww,a)=some (Classification.AnnularReading.word A S,n))
      (s : coversSlots ww=true) (c : r.charges.all (fun q => allowed ww q || extra ww a q)=true) : False := by
    obtain ⟨hw,han⟩:=Prod.mk.inj (Option.some.inj h)
    subst ww a
    obtain ⟨O,H⟩:=Classification.AnnularReading.actual_faces A S h16 (by decide) Q ho
    apply DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.2.checked_rows r hr) (layout S O H h16 (by decide)).point
    intro q hq
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp c q hq) with base|ext
    · exact physical_points S O H h16 (by decide) ho hn hu hx hd s q base
    · have small : n≤2357 := by simp [steps] at ha; omega
      exact extra_physical S O H (by decide) h16 Q ho hu hp n small hz hm s ext
  simp only [probe] at he
  split at he
  · cases he
  · split at he
    · next yes => exact fits _ he (Bool.and_eq_true_iff.mp yes).1 (Bool.and_eq_true_iff.mp yes).2
    · cases he

end
end DiskCovering.N28.Lower.B16.LowDegree.SinglePaid
