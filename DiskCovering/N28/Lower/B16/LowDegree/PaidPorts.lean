module

public import DiskCovering.N28.Lower.B16.LowDegree.RingDomain
public import DiskCovering.N28.Lower.B16.LowDegree.LocalPort
meta import DiskCovering.N28.Lower.B16.LowDegree.RingDomain
meta import DiskCovering.N28.Lower.B16.LowDegree.LocalPort

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.PaidPorts
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.LocalPort

/-- Decode the unique position written in the original row key. The longer
position "10" occurs only on the eleven-shell sources. -/
def decode (k : Nat) (key : Nat) : Option (List Nat×Port k) := do
  let d:=key%256-48
  if !(d=2 ∨ d=3 ∨ d=4) then none else
    let two:=key/256^2%256=49
    let m:=if two then 2 else 1
    let i:=if two then 10+(key/256%256-48) else key/256%256-48
    let head:=key/256^(m+4)
    if h : i<k then
      let p : Port k:=⟨⟨i,h⟩,Fin.ofNat 3 (d-2)⟩
      let w:=List.ofFn (fun j : Fin k => head/256^(k-j.val)%256-48)
      let label:=if d=2 then "ear" else "fan"
      let digits:=w.foldl (fun n t=>256*n+(48+t)) (ascii "port:")
      if key=(((digits*256+110)*256^3+ascii label)*256^m+ascii (toString i))*256+(48+d)
        then some (w,p) else none
    else none

def source {k : Nat} [NeZero k] (r : Row) : Option (List Nat×Port k) := do
  let (w,p)←decode k r.key
  if p.valid && DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots w && r.charges.all (p.accepts w) then some (w,p) else none

def anchors (k : Nat) [NeZero k] := (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.rows k).flatMap (fun b => b.2.rows.filterMap (source (k:=k)))

private theorem rawAscii_eq (s : String) : Lower.NativeKernel.rawAscii s = ascii s := rfl

private theorem rawPolygon_eq (l : List Site) :
    (Lower.NativeKernel.rawPolygon l).map fromRawArc = DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon l := by
  unfold Lower.NativeKernel.rawPolygon DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range, List.size_toArray, fromRawArc, Arc.mk.injEq, and_true]
  have hgetD (m : Nat) : l.toArray.getD m ⟨0, by decide⟩ = l.getD m 0 := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.toList_toArray,
      List.getD_eq_getElem?_getD]
    cases l[m]? <;> rfl
  exact ⟨hgetD i, hgetD ((i + 1) % l.length)⟩

private theorem rawTriangles_eq (x : Site) (s : List (Site × Site)) :
    (Lower.NativeKernel.rawTriangles x s).map fromRawArc = DiskCovering.N28.Lower.B16.LowDegree.PortBalance.triangles x s := by
  unfold Lower.NativeKernel.rawTriangles DiskCovering.N28.Lower.B16.LowDegree.PortBalance.triangles
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  simp [fromRawArc]

private theorem map_erase_of_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (a : α) (l : List α) :
    (l.erase a).map f = (l.map f).erase (f a) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx
      simp [List.erase_cons_head]
    · have hfx : f x ≠ f a := hf.ne hx
      simp [List.erase_cons_tail, beq_eq_false_iff_ne.mpr hx,
        beq_eq_false_iff_ne.mpr hfx, ih]

private theorem listNodupNat_eq (l : List Nat) :
    Lower.NativeKernel.listNodupNat l = decide l.Nodup := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Lower.NativeKernel.listNodupNat
    rw [ih, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      List.nodup_cons, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]

private theorem all_congr {α : Type*} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private def toPort (k : Nat) [NeZero k] (x : List Nat × Nat × Nat) : Option (List Nat × Port k) :=
  if hi : x.2.1 < k then some (x.1, ⟨⟨x.2.1, hi⟩, Fin.ofNat 3 x.2.2⟩) else none

private theorem rawDecodePortKey_eq (k : Nat) [NeZero k] (key : Nat) :
    (Lower.NativeKernel.rawDecodePortKey k key).bind (toPort k) = decode k key := by
  unfold Lower.NativeKernel.rawDecodePortKey decode
  dsimp only
  by_cases hd : key % 256 - 48 = 2 ∨ key % 256 - 48 = 3 ∨ key % 256 - 48 = 4
  · have hdb : (!(key % 256 - 48 == 2 || key % 256 - 48 == 3 || key % 256 - 48 == 4)) = false := by
      rcases hd with h | h | h <;> simp [h]
    rw [hdb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg : (!decide (key % 256 - 48 = 2 ∨ key % 256 - 48 = 3 ∨ key % 256 - 48 = 4)) = false := by
      simp [hd]
    rw [hneg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq2 : (key / 256 ^ 2 % 256 == 49) = decide (key / 256 ^ 2 % 256 = 49) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq2]
    set two := decide (key / 256 ^ 2 % 256 = 49)
    set m := if two then 2 else 1
    set i := if two then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48
    set head := key / 256 ^ (m + 4)
    by_cases hi : i < k
    · have hi' : (if key / 256 ^ 2 % 256 = 49 then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48) < k := by
        simpa [i, two] using hi
      rw [ite_eq_left hi, dite_eq_left hi']
      have hw : ((List.range k).map fun j => head / 256 ^ (k - j) % 256 - 48) =
          List.ofFn (fun j : Fin k => head / 256 ^ (k - j.val) % 256 - 48) := by
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hlab : (if key % 256 - 48 == 2 then "ear" else "fan") =
          (if key % 256 - 48 = 2 then "ear" else "fan") := by
        by_cases h2 : key % 256 - 48 = 2
        · simp [h2]
        · simp [h2]
      rw [hw, hlab]
      rw [rawAscii_eq "port:", rawAscii_eq (if key % 256 - 48 = 2 then "ear" else "fan"),
        rawAscii_eq (toString i)]
      have h49m : (if key / 256 ^ 2 % 256 = 49 then 2 else 1) = m := by simp [m, two]
      have h49i : (if key / 256 ^ 2 % 256 = 49 then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48) = i := by
        simp [i, two]
      by_cases hke : key =
          (((List.foldl (fun n t => 256 * n + (48 + t)) (ascii "port:")
                (List.ofFn fun j : Fin k => head / 256 ^ (k - j.val) % 256 - 48) * 256 + 110) *
              256 ^ 3 + ascii (if key % 256 - 48 = 2 then "ear" else "fan")) *
            256 ^ m + ascii (toString i)) * 256 + (48 + (key % 256 - 48))
      · have hke' : key =
            ((((List.foldl (fun n t => 256 * n + (48 + t)) (ascii "port:")
                    (List.ofFn fun j : Fin k =>
                      key / 256 ^ ((if key / 256 ^ 2 % 256 = 49 then 2 else 1) + 4) / 256 ^ (k - j.val) % 256 - 48) *
                  256 + 110) * 256 ^ 3 + ascii (if key % 256 - 48 = 2 then "ear" else "fan")) *
                256 ^ if key / 256 ^ 2 % 256 = 49 then 2 else 1) +
              ascii (toString (if key / 256 ^ 2 % 256 = 49 then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48))) *
            256 + (48 + (key % 256 - 48)) := by
          simpa only [head, h49m, h49i] using hke
        rw [ite_eq_left (beq_iff_eq.mpr hke), ite_eq_left hke']
        simp only [Option.bind_some, toPort, hi, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
          LocalPort.Port.mk.injEq, Fin.ext_iff, Fin.val_ofNat]
        exact ⟨by simp only [head, h49m], h49i.symm, Nat.mod_mod _ _⟩
      · have hke' : ¬key =
            ((((List.foldl (fun n t => 256 * n + (48 + t)) (ascii "port:")
                    (List.ofFn fun j : Fin k =>
                      key / 256 ^ ((if key / 256 ^ 2 % 256 = 49 then 2 else 1) + 4) / 256 ^ (k - j.val) % 256 - 48) *
                  256 + 110) * 256 ^ 3 + ascii (if key % 256 - 48 = 2 then "ear" else "fan")) *
                256 ^ if key / 256 ^ 2 % 256 = 49 then 2 else 1) +
              ascii (toString (if key / 256 ^ 2 % 256 = 49 then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48))) *
            256 + (48 + (key % 256 - 48)) := by
          simpa only [head, h49m, h49i] using hke
        rw [beq_eq_false_iff_ne.mpr hke, ite_eq_right hke']
        rfl
    · have hi' : ¬ (if key / 256 ^ 2 % 256 = 49 then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48) < k := by
        simpa [i, two] using hi
      rw [ite_eq_right hi, dite_eq_right hi']
      rfl
  · have hdb : (!(key % 256 - 48 == 2 || key % 256 - 48 == 3 || key % 256 - 48 == 4)) = true := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      tauto
    rw [ite_eq_left hdb]
    have hpos : (!decide (key % 256 - 48 = 2 ∨ key % 256 - 48 = 3 ∨ key % 256 - 48 = 4)) = true := by
      simp [hd]
    rw [ite_eq_left hpos]
    rfl

private theorem rawDecodePortKey_props {k key : Nat} {w : List Nat} {i kind : Nat}
    (h : Lower.NativeKernel.rawDecodePortKey k key = some (w, i, kind)) :
    w.length = k ∧ i < k ∧ kind < 3 := by
  unfold Lower.NativeKernel.rawDecodePortKey at h
  dsimp only at h
  by_cases h1 : (key % 256 - 48 == 2 || key % 256 - 48 == 3 || key % 256 - 48 == 4) = true
  · rw [h1, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
    by_cases h2 : (if (key / 256 ^ 2 % 256 == 49) = true
        then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48) < k
    · rw [ite_eq_left h2] at h
      by_cases h3 : (key ==
          (((List.foldl (fun n t => 256 * n + (48 + t)) (Lower.NativeKernel.rawAscii "port:")
                (List.map (fun j =>
                  key / 256 ^ ((if (key / 256 ^ 2 % 256 == 49) = true then 2 else 1) + 4) /
                    256 ^ (k - j) % 256 - 48) (List.range k)) * 256 + 110) * 256 ^ 3 +
              Lower.NativeKernel.rawAscii (if (key % 256 - 48 == 2) = true then "ear" else "fan")) *
            256 ^ (if (key / 256 ^ 2 % 256 == 49) = true then 2 else 1) +
            Lower.NativeKernel.rawAscii (toString
              (if (key / 256 ^ 2 % 256 == 49) = true
               then 10 + (key / 256 % 256 - 48) else key / 256 % 256 - 48))) *
          256 + (48 + (key % 256 - 48))) = true
      · rw [ite_eq_left h3] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp, h2, Nat.mod_lt _ (by decide)⟩
      · rw [ite_eq_right h3] at h
        cases h
    · rw [ite_eq_right h2] at h
      cases h
  · have h1f : (!(key % 256 - 48 == 2 || key % 256 - 48 == 3 || key % 256 - 48 == 4)) = true := by
      simp [h1]
    rw [ite_eq_left h1f] at h
    cases h

private theorem rawPortRow_eq (k : Nat) [NeZero k] (r : Lower.NativeKernel.RawPriceRow) :
    (Lower.NativeKernel.rawPortRow k (Lower.NativeKernel.rawCycle 0 16)
      (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 k) r).bind (toPort k) =
    source (k := k) (fromRawPriceRow r) := by
  unfold Lower.NativeKernel.rawPortRow source
  have hdec := rawDecodePortKey_eq k r.key
  cases hraw : Lower.NativeKernel.rawDecodePortKey k r.key with
  | none =>
    have hrk : (fromRawPriceRow r).key = r.key := rfl
    rw [hraw] at hdec
    change none = decode k r.key at hdec
    rw [hrk, ← hdec]
    rfl
  | some x =>
    rcases x with ⟨w, start, kind⟩
    obtain ⟨hwlen, hstart, hk3⟩ := rawDecodePortKey_props hraw
    rw [hraw] at hdec
    change toPort k (w, start, kind) = decode k r.key at hdec
    simp only [toPort, hstart, ↓reduceDIte] at hdec
    have hrk : (fromRawPriceRow r).key = r.key := rfl
    rw [hrk, ← hdec]
    dsimp only [bind, Option.bind]
    set p : Port k := ⟨⟨start, hstart⟩, Fin.ofNat 3 kind⟩
    have hpk : p.kind.val = kind % 3 := by simp [p]
    have hkind_eq : p.kind = 0 ↔ kind == 0 := by
      simp only [Fin.ext_iff, Fin.val_zero, hpk, Nat.mod_eq_of_lt hk3, beq_iff_eq]
    have hkind_val : p.kind.val = kind := by
      rw [hpk, Nat.mod_eq_of_lt hk3]
    have hlen_eq : p.length = (if kind == 0 then 1 else kind + 2) := by
      unfold LocalPort.Port.length
      by_cases h0 : p.kind = 0
      · rw [ite_eq_left h0, ite_eq_left (hkind_eq.mp h0)]
      · rw [ite_eq_right h0, ite_eq_right (mt hkind_eq.mpr h0), hkind_val]
    have hstep_val (j : Nat) : (p.start + Fin.ofNat k j).val = (start + j % k) % k := by
      simp [p, Fin.val_add]
    have hsteps_eq :
        ((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k) =
          p.steps.map Fin.val := by
      unfold LocalPort.Port.steps
      rw [hlen_eq, List.map_map]
      apply List.map_congr_left
      intro j _
      exact (hstep_val j).symm
    have hnodup_eq : Lower.NativeKernel.listNodupNat
        ((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k) =
        decide p.steps.Nodup := by
      rw [hsteps_eq, listNodupNat_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact List.nodup_map_iff Fin.val_injective
    have htop_eq : (if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
        else Lower.NativeKernel.rawSite (32 + k)) = p.top := by
      unfold LocalPort.Port.top LocalPort.Port.shell
      rw [DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq]
      by_cases h0 : p.kind = 0
      · rw [ite_eq_left (hkind_eq.mp h0), ite_eq_left h0]
        congr 2
      · rw [ite_eq_right (mt hkind_eq.mpr h0), ite_eq_right h0]
    have hedges_eq :
        (((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k).map
          fun j => (Lower.NativeKernel.rawSite (32 + j),
            Lower.NativeKernel.rawSite (32 + (j + 1 % k) % k))) = p.edges := by
      rw [hsteps_eq, List.map_map]
      unfold LocalPort.Port.edges LocalPort.Port.shell
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq]
      have hj1 : (j + (1 : Fin k)).val = (j.val + 1 % k) % k := by
        simp [Fin.val_add]
      rw [hj1]
    have hcut_eq :
        (if kind == 0 then
          Lower.NativeKernel.rawPolygon (((List.range k).erase ((start + 1 % k) % k)).map fun j =>
            Lower.NativeKernel.rawSite (32 + j))
        else
          Lower.NativeKernel.rawPolygon (((List.range (k - (if kind == 0 then 1 else kind + 2) + 1)).map
            fun j => Lower.NativeKernel.rawSite (32 + (start + ((if kind == 0 then 1 else kind + 2) + j) % k) % k)) ++
            [if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
             else Lower.NativeKernel.rawSite (32 + k)])).map fromRawArc = p.cut := by
      unfold LocalPort.Port.cut
      by_cases h0 : p.kind = 0
      · rw [ite_eq_left (hkind_eq.mp h0), ite_eq_left h0, rawPolygon_eq]
        congr 1
        have hfr : List.range k = (List.finRange k).map Fin.val := by
          apply List.ext_getElem <;> simp
        have hs1 : (start + 1 % k) % k = (p.start + 1).val := by
          change (start + 1 % k) % k = (p.start + Fin.ofNat k 1).val
          exact (hstep_val 1).symm
        rw [hfr, hs1, ← map_erase_of_inj Fin.val_injective, List.map_map]
        apply List.map_congr_left
        intro j _
        exact DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq (32 + j.val)
      · rw [ite_eq_right (mt hkind_eq.mpr h0), ite_eq_right h0, rawPolygon_eq]
        congr 1
        rw [htop_eq, ← hlen_eq]
        congr 1
    have hvalid_eq : (Lower.NativeKernel.listNodupNat
          ((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k) &&
        Lower.NativeKernel.portBalanceAgreesRaw
          ((if kind == 0 then
            Lower.NativeKernel.rawPolygon (((List.range k).erase ((start + 1 % k) % k)).map fun j =>
              Lower.NativeKernel.rawSite (32 + j))
          else
            Lower.NativeKernel.rawPolygon (((List.range (k - (if kind == 0 then 1 else kind + 2) + 1)).map
              fun j => Lower.NativeKernel.rawSite (32 + (start + ((if kind == 0 then 1 else kind + 2) + j) % k) % k)) ++
              [if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
               else Lower.NativeKernel.rawSite (32 + k)])) ++
            Lower.NativeKernel.rawTriangles
              (if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
               else Lower.NativeKernel.rawSite (32 + k))
              (((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k).map
                fun j => (Lower.NativeKernel.rawSite (32 + j),
                  Lower.NativeKernel.rawSite (32 + (j + 1 % k) % k))))
          (Lower.NativeKernel.rawCycle 32 k)) = p.valid := by
      unfold LocalPort.Port.valid
      rw [hnodup_eq, DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees_eq_raw, List.map_append, hcut_eq, hedges_eq, htop_eq,
        rawTriangles_eq, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCycle_eq]
    have hcov_eq : Lower.NativeKernel.rawCoversSlots w (Lower.NativeKernel.rawSlots w) =
        DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots w := DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCoversSlots_eq w
    have hcharges_eq : r.charges.all (fun q =>
        (match q with
         | .upperArea arcs _ cn cd =>
           kind == 0 && w.getD ((start + 1 % k) % k) 0 == 1 &&
             arcs == Lower.NativeKernel.rawCycle 16 16 &&
             Lower.NativeKernel.rawRatEq cn cd (38 * 129903810568 - 1196 * 100000000) 100000000000
         | _ => false) ||
        (match q with
         | .upperNorm a _ cn cd =>
           k == 11 && kind != 0 && a == (if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
             else Lower.NativeKernel.rawSite (32 + k)) &&
             Lower.NativeKernel.rawRatEq cn cd 41360948329317318025 127379429153172692721
         | _ => false) ||
        Lower.NativeKernel.rawMarkedAllowed k (Lower.NativeKernel.rawCycle 0 16)
          (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 k)
          (Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w))
          (Lower.NativeKernel.rawWeakFaces w)
          (Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w)) q ||
        (match q with
         | .face a b c _ _ _ _ =>
           (((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k).map
             fun j => (Lower.NativeKernel.rawSite (32 + j),
               Lower.NativeKernel.rawSite (32 + (j + 1 % k) % k),
               if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
               else Lower.NativeKernel.rawSite (32 + k))).contains (a, b, c)
         | .upperArea arcs _ cn cd =>
           arcs == (if kind == 0 then
             Lower.NativeKernel.rawPolygon (((List.range k).erase ((start + 1 % k) % k)).map fun j =>
               Lower.NativeKernel.rawSite (32 + j))
           else
             Lower.NativeKernel.rawPolygon (((List.range (k - (if kind == 0 then 1 else kind + 2) + 1)).map
               fun j => Lower.NativeKernel.rawSite (32 + (start + ((if kind == 0 then 1 else kind + 2) + j) % k) % k)) ++
               [if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
                else Lower.NativeKernel.rawSite (32 + k)])) &&
           Lower.NativeKernel.rawRatEq cn cd
             ((22 - (k : Int) - ((if kind == 0 then 1 else kind + 2 : Nat) : Int)) * 129903810568) 100000000000
         | _ => false)) =
        (fromRawPriceRow r).charges.all (p.accepts w) := by
      change _ = (r.charges.map fromRawCharge).all (p.accepts w)
      rw [List.all_map]
      apply all_congr
      intro q _
      change _ = ((p.fourTip w (fromRawCharge q) || p.radial (fromRawCharge q)) ||
        (DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w (fromRawCharge q) ||
          (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape (fromRawCharge q)).any fun h => p.localShapes.contains h))
      have hma : Lower.NativeKernel.rawMarkedAllowed k (Lower.NativeKernel.rawCycle 0 16)
          (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawCycle 32 k)
          (Lower.NativeKernel.rawBandArcs (Lower.NativeKernel.rawCycle 16 16) (Lower.NativeKernel.rawSlots w))
          (Lower.NativeKernel.rawWeakFaces w)
          (Lower.NativeKernel.rawMarkedFaces (Lower.NativeKernel.rawSlots w)) q =
          DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.allowed w (fromRawCharge q) := by
        simpa only [hwlen] using DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawMarkedAllowed_eq w q
      cases q with
      | upperArea arcs pr cn cd =>
        dsimp only
        rw [hma]
        have hfour : (kind == 0 && w.getD ((start + 1 % k) % k) 0 == 1 &&
            arcs == Lower.NativeKernel.rawCycle 16 16 &&
            Lower.NativeKernel.rawRatEq cn cd (38 * 129903810568 - 1196 * 100000000) 100000000000) =
            p.fourTip w (fromRawCharge (.upperArea arcs pr cn cd)) := by
          rw [Bool.eq_iff_iff]
          unfold LocalPort.Port.fourTip fromRawCharge
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawArcs_beq_iff,
            DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCycle_eq, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000)]
          have hst1 : (start + 1 % k) % k = (p.start + 1).val := by
            change (start + 1 % k) % k = (p.start + Fin.ofNat k 1).val
            exact (hstep_val 1).symm
          have hqcap : ((38 * 129903810568 - 1196 * 100000000 : Int) : ℚ) / (100000000000 : Nat) =
              38 * DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap - 1196 / 1000 := by
            norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap]
          rw [hkind_eq, beq_iff_eq, hst1, hqcap]
          tauto
        have hloc : (arcs == (if kind == 0 then
              Lower.NativeKernel.rawPolygon (((List.range k).erase ((start + 1 % k) % k)).map fun j =>
                Lower.NativeKernel.rawSite (32 + j))
            else
              Lower.NativeKernel.rawPolygon (((List.range (k - (if kind == 0 then 1 else kind + 2) + 1)).map
                fun j => Lower.NativeKernel.rawSite (32 + (start + ((if kind == 0 then 1 else kind + 2) + j) % k) % k)) ++
                [if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
                 else Lower.NativeKernel.rawSite (32 + k)])) &&
            Lower.NativeKernel.rawRatEq cn cd
              ((22 - (k : Int) - ((if kind == 0 then 1 else kind + 2 : Nat) : Int)) * 129903810568) 100000000000) =
            (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape (fromRawCharge (.upperArea arcs pr cn cd))).any fun h => p.localShapes.contains h := by
          rw [Bool.eq_iff_iff]
          simp only [fromRawCharge, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape, Option.any_some, Bool.and_eq_true,
            DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawArcs_beq_iff, decide_eq_true_eq, hcut_eq,
            DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000),
            List.contains_iff_mem, LocalPort.Port.localShapes, List.mem_append, List.mem_map,
            reduceCtorEq, List.mem_singleton, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape.area.injEq]
          rw [← hlen_eq]
          have hq : (((22 - (k : Int) - (p.length : Int)) * 129903810568 : Int) : ℚ) / (100000000000 : Nat) =
              (22 - (k : ℚ) - p.length) * DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap := by
            unfold DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap; push_cast; ring
          rw [hq]
          tauto
        have hrad_f : p.radial (fromRawCharge (.upperArea arcs pr cn cd)) = false := by
          simp [LocalPort.Port.radial, fromRawCharge]
        simp only [hfour, hloc, hrad_f, Bool.or_false, Bool.or_assoc]
      | upperNorm a pr cn cd =>
        dsimp only
        rw [hma]
        have hrad : (k == 11 && kind != 0 && a == (if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
              else Lower.NativeKernel.rawSite (32 + k)) &&
            Lower.NativeKernel.rawRatEq cn cd 41360948329317318025 127379429153172692721) =
            p.radial (fromRawCharge (.upperNorm a pr cn cd)) := by
          rw [Bool.eq_iff_iff]
          unfold LocalPort.Port.radial fromRawCharge
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
            DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawRatEq_iff _ _ _ _ (by decide : 0 < 127379429153172692721)]
          have hkn : p.kind ≠ 0 ↔ kind ≠ 0 := not_congr (hkind_eq.trans beq_iff_eq)
          have htop_eq' : (if kind = 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
              else Lower.NativeKernel.rawSite (32 + k)) = p.top := by
            simpa only [beq_iff_eq] using htop_eq
          have hqrad : ((41360948329317318025 : Int) : ℚ) / ((127379429153172692721 : Nat) : ℚ) = (5 - 1 / U) ^ 2 := by
            norm_num [U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadiusQ]
          rw [← hkn, htop_eq', hqrad, and_assoc, and_assoc]
        have hfour_f : p.fourTip w (fromRawCharge (.upperNorm a pr cn cd)) = false := by
          simp [LocalPort.Port.fourTip, fromRawCharge]
        have hloc_f : (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape (fromRawCharge (.upperNorm a pr cn cd))).any
            (fun h => p.localShapes.contains h) = false := by
          simp [fromRawCharge, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape]
        simp only [hrad, hfour_f, hloc_f, Bool.false_or, Bool.or_false]
      | face a b c _ _ _ _ =>
        dsimp only
        rw [hma]
        have hfaces : ((((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k).map
              fun j => (Lower.NativeKernel.rawSite (32 + j),
                Lower.NativeKernel.rawSite (32 + (j + 1 % k) % k),
                if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
                else Lower.NativeKernel.rawSite (32 + k)))) =
            p.steps.map (fun j => (LocalPort.Port.shell j, LocalPort.Port.shell (j + 1), p.top)) := by
          rw [hsteps_eq, List.map_map]
          apply List.map_congr_left
          intro j _
          have hj1 : (j + (1 : Fin k)).val = (j.val + 1 % k) % k := by simp [Fin.val_add]
          dsimp only [Function.comp_def]
          rw [htop_eq]
          simp only [DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq, LocalPort.Port.shell, hj1]
        have hloc : ((((List.range (if kind == 0 then 1 else kind + 2)).map fun j => (start + j % k) % k).map
              fun j => (Lower.NativeKernel.rawSite (32 + j),
                Lower.NativeKernel.rawSite (32 + (j + 1 % k) % k),
                if kind == 0 then Lower.NativeKernel.rawSite (32 + (start + 2 % k) % k)
                else Lower.NativeKernel.rawSite (32 + k))).contains (a, b, c)) =
            (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape (fromRawCharge (.face a b c 0 0 0 0))).any fun h => p.localShapes.contains h := by
          rw [hfaces, Bool.eq_iff_iff]
          simp only [fromRawCharge, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape, Option.any_some, List.contains_iff_mem,
            LocalPort.Port.localShapes, List.mem_append, List.mem_singleton, reduceCtorEq, or_false,
            List.mem_map, Prod.mk.injEq, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape.face.injEq]
        rw [hloc]
        rfl
      | equalPair _ _ _ _ _ _ | diagonal _ _ | winding _ _ =>
        dsimp only
        rw [hma]
        simp only [fromRawCharge, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape]
        have hnone : ∀ {s : DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape},
            (match s with | .face _ _ _ | .area _ _ => false | _ => true) →
            Option.any (fun h => p.localShapes.contains h) (some s) = false := by
          intro s hs
          rw [Option.any_some, Bool.eq_false_iff]
          intro hc
          cases s with
          | face _ _ _ | area _ _ => cases hs
          | _ => simp [LocalPort.Port.localShapes] at hc
        rw [hnone rfl]
        rfl
      | rod _ _ _ _ _ | lowerNorm _ _ _ _ | mixedArea _ _ _ _ _
      | weightedArea _ _ _ _ _ | lowerArea _ _ _ _ =>
        dsimp only
        rw [hma]
        rfl
    rw [hvalid_eq]
    cases hv : p.valid
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hcov_eq]
      cases hc : DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots w
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        erw [hcharges_eq]
        cases (fromRawPriceRow r).charges.all (p.accepts w)
        · rfl
        · change toPort k (w, start, kind) = some (w, p)
          simp [toPort, hstart, p]

private theorem filterMap_bind_eq {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (l : List α) :
    (l.filterMap f).filterMap g = l.filterMap (fun a => (f a).bind g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons]
    cases ha : f a with
    | none => simpa [ha] using ih
    | some b =>
      simp only [Option.bind_some]
      cases gb : g b with
      | none => simp [gb, ih]
      | some c => simp [gb, ih]

@[no_expose] def anchorsFast (k : Nat) [NeZero k] : List (List Nat × Port k) :=
  (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.rows k).flatMap fun b =>
    if b.1.any (fun key => (decode k key).isSome) then
      match Lower.NativeKernel.filterPaidPortPayload k b.2.code.size b.2.code.encoded with
      | some raw => raw.filterMap (toPort k)
      | none => b.2.rows.filterMap (source (k := k))
    else []

@[csimp] theorem anchors_eq_fast : @anchors = @anchorsFast := by
  funext k _
  unfold anchors anchorsFast
  apply List.flatMap_congr
  intro b _
  by_cases hkey : b.1.any (fun key => (decode k key).isSome) = true
  · rw [ite_eq_left hkey]
    cases hfp : Lower.NativeKernel.filterPaidPortPayload k b.2.code.size b.2.code.encoded with
    | none => rfl
    | some raw =>
      dsimp only
      unfold Lower.NativeKernel.filterPaidPortPayload at hfp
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
            subst raw
            obtain ⟨rs0, hrs0⟩ := Option.isSome_iff_exists.mp b.2.valid
            have hbrow : b.2.rows = rs0 := by rw [b.2.rows_eq, hrs0]; rfl
            have hdec : DiskCovering.N28.Lower.Energy.Area.Network.decode b.2.code = some b.2.rows := hbrow ▸ hrs0
            obtain ⟨rawRows', hraw', hmap⟩ := DiskCovering.N28.Lower.Energy.Area.Network.decode_raw_of_decoded hdec hv hneg
            rw [hrows] at hraw'
            cases hraw'
            rw [hmap, List.filterMap_map, filterMap_bind_eq]
            apply List.filterMap_congr
            intro r _
            exact (rawPortRow_eq k r).symm
        · have hne : (values.getD 0 0 != -1) = true := bne_iff_ne.mpr hneg
          rw [hne] at hfp
          simp at hfp
  · rw [ite_eq_right hkey]
    rw [List.filterMap_eq_nil_iff]
    intro r hr
    have hmem : r.key ∈ b.1 := by
      rw [← b.2.keys_eq]
      exact List.mem_map_of_mem hr
    have hnone : (decode k r.key).isSome = false := by
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      exact hkey (List.any_eq_true.mpr ⟨r.key, hmem, htrue⟩)
    unfold source
    cases hdk : decode k r.key with
    | none => rfl
    | some _ => simp [hdk] at hnone

theorem counts : ((anchors 9).length,(anchors 10).length,(anchors 11).length)=(177,2114,5905) := by native_decide

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev) (p : Port k)

theorem excludes (h16 : C.count=16) (hk : 3≤k ∧ k≤11) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (hp : PrivateWitnesses d σ) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5)
    (hit : (DiskCovering.N28.Lower.Classification.AnnularReading.word A S,p)∈anchors k) : ¬Occurs S p := by
  intro occurs
  obtain ⟨b,_,hr⟩:=List.mem_flatMap.mp hit
  obtain ⟨r,hm,eq⟩:=List.mem_filterMap.mp hr
  have fits : p.valid=true ∧ DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots (DiskCovering.N28.Lower.Classification.AnnularReading.word A S)=true ∧
      r.charges.all (p.accepts (DiskCovering.N28.Lower.Classification.AnnularReading.word A S))=true := by
    cases hit : decode k r.key with
    | none => simp [source,hit] at eq
    | some pair =>
      rcases pair with ⟨w,t⟩
      have test : (if (t.valid && DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.coversSlots w && r.charges.all (t.accepts w)) = true
          then some (w,t) else none) = some (DiskCovering.N28.Lower.Classification.AnnularReading.word A S,p) := by
        rw [source, hit] at eq
        exact eq
      split at test
      next ok =>
        have e := Option.some.inj test
        cases e
        simpa only [Bool.and_eq_true, and_assoc] using ok
      next => contradiction
  obtain ⟨Y,hy⟩:=physical S p h16 hk Q ho hn hu hp hx hd fits.1 fits.2.1 occurs
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.2.checked_rows r hm) Y (fun q hq=>hy _ (List.all_eq_true.mp fits.2.2 _ hq))

theorem original (A : Frame d σ C) (h16 : C.count=16) (hk : A.rim.size=k) (width : k=9 ∨ k=10 ∨ k=11)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (span : ∀ i,A.advance i≤3)
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) (hp : PrivateWitnesses d σ)
    {x : Fin 28} (hx : x∉unitBoundaryCells d) (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) :
    ∃ (rev : Bool) (S : Reading k A.rim.size rev),word A S∈DiskCovering.N28.Lower.B16.LowDegree.RingDomain.remaining k ∧
      ∀ p : Port k,(word A S,p)∈anchors k → ¬Occurs S p := by
  obtain ⟨rev,S,hw⟩ := DiskCovering.N28.Lower.B16.LowDegree.RingDomain.original A h16 hk width Q ho span hn hu hx hd
  exact ⟨rev,S,hw,fun p h => excludes S p h16 (by omega) Q ho hn hu.le hp hx hd h⟩
end
end DiskCovering.N28.Lower.B16.LowDegree.PaidPorts
