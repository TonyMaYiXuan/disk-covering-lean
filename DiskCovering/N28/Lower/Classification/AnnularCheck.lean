module

public import DiskCovering.N28.Lower.Classification.AnnularRodRows
public import DiskCovering.N28.Lower.Classification.WordKey

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.AnnularCheck
open Root (upperRadius)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount

inductive Format | b15 | nine15 | b18 deriving DecidableEq
def key (f : Format) (w : Nat) := match f with
  | .b15 => w
  | .nine15 => ascii "nine_shell_"*256^9+w
  | .b18 => w*256^6+ascii ":base:"
def stem (f : Format) (n : Nat) := match f with | .b15 => n | .nine15 => n-ascii "nine_shell_"*256^9 | .b18 => n/256^6
def base (f : Format) (n : Nat) := match f with | .b15 => true | .nine15 => decide (ascii "nine_shell_"*256^9≤n) | .b18 => n%256^6 == ascii ":base:"
private theorem chars : ascii ":base:"<256^6 := by decide +kernel
theorem stem_key (f : Format) (w : Nat) : stem f (key f w)=w ∧ base f (key f w)=true := by
  cases f
  · exact ⟨rfl,rfl⟩
  · have recover (tag : Nat) :
        tag + w - tag = w ∧ decide (tag ≤ tag + w) = true :=
      ⟨Nat.add_sub_cancel_left _ _, decide_eq_true (Nat.le_add_right _ _)⟩
    exact recover (ascii "nine_shell_" * 256^9)
  · constructor
    · change (w * 256^6 + ascii ":base:") / 256^6 = w
      rw [Nat.mul_comm w, Nat.mul_add_div (pow_pos (by decide : (0 : Nat) < 256) 6),
        Nat.div_eq_of_lt chars, Nat.add_zero]
    · change ((w * 256^6 + ascii ":base:") % 256^6 == ascii ":base:") = true
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt chars]
      exact beq_self_eq_true _

def rowCheck (b k : Nat) (f : Format) (r : Row) :=
  !(base f r.key) || r.charges.all (DiskCovering.N28.Lower.Classification.AnnularRodRows.test b (fun i : Fin k => DiskCovering.N28.Lower.Classification.WordKey.digit k (stem f r.key) i.val))
def blockCheck (b k : Nat) (f : Format) {ks : List Nat} (B : Block ks) :=
  B.rows.all (rowCheck b k f)

private def formatCode : Format → Nat
  | .b15 => 0
  | .nine15 => 1
  | .b18 => 2

private theorem rawAscii_eq (s : String) : Lower.NativeKernel.rawAscii s = ascii s := rfl

private theorem annularBase_eq_b15 (n : Nat) :
    Lower.NativeKernel.annularBase 0 n = base .b15 n := rfl

private theorem annularBase_eq_b18 (n : Nat) :
    Lower.NativeKernel.annularBase 2 n = base .b18 n :=
  congrArg (fun x => (n % 256 ^ 6 == x)) (rawAscii_eq ":base:")

private theorem annularStem_eq_b15 (n : Nat) :
    Lower.NativeKernel.annularStem 0 n = stem .b15 n := rfl

private theorem annularStem_eq_b18 (n : Nat) :
    Lower.NativeKernel.annularStem 2 n = stem .b18 n := rfl

private theorem rawSite_eq (i : Nat) : Lower.NativeKernel.rawSite i = DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.siteAt i := by
  apply Fin.ext; rfl

private theorem rawCycle_eq (off n : Nat) :
    (Lower.NativeKernel.rawCycle off n).map fromRawArc = DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle off n := by
  unfold Lower.NativeKernel.rawCycle DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, fromRawArc, rawSite_eq]

private theorem fromRawArc_inj : Function.Injective fromRawArc := by
  intro a b h; cases a; cases b; simp only [fromRawArc, DiskCovering.N28.Lower.Energy.Area.Network.Arc.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem rawArcs_beq_iff (a b : List Lower.NativeKernel.RawArc) :
    (a == b) = decide (a.map fromRawArc = b.map fromRawArc) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => congrArg _ h, fun h => List.map_injective_iff.mpr fromRawArc_inj h⟩

private theorem rawRatEq_iff (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) (hd2 : 0 < d2) :
    Lower.NativeKernel.rawRatEq n1 d1 n2 d2 = true ↔ (n1 : ℚ) / d1 = (n2 : ℚ) / d2 := by
  unfold Lower.NativeKernel.rawRatEq
  have hd2q : (d2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd2)
  by_cases hd1 : d1 = 0
  · subst hd1
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, Nat.cast_zero, div_zero]
    constructor
    · intro h; simp [h]
    · intro h
      have h0 : (n2 : ℚ) = 0 := (div_eq_zero_iff.mp h.symm).resolve_right hd2q
      exact_mod_cast h0
  · have hd1q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd1
    simp only [beq_eq_false_iff_ne.mpr hd1, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rw [div_eq_div_iff hd1q hd2q]
    exact_mod_cast Iff.rfl

private theorem rawAnnularFaces_toList (b k st : Nat) :
    (Lower.NativeKernel.rawAnnularFaces b k st).toList.map (fun t => [t.1, t.2.1, t.2.2]) =
      DiskCovering.N28.Lower.Classification.AnnularRodRows.faces b (fun i : Fin k => DiskCovering.N28.Lower.Classification.WordKey.digit k st i.val) := by
  let g : Fin k → Nat := fun i => DiskCovering.N28.Lower.Classification.WordKey.digit k st i.val
  have hstrip (i : Fin k) :
      (Lower.NativeKernel.rawAnnularStrip b k i.val (DiskCovering.N28.Lower.Classification.AnnularRodRows.incoming g i) (g i)).map
          (fun t => [t.1, t.2.1, t.2.2]) = DiskCovering.N28.Lower.Classification.AnnularRodRows.strip b g i := by
    unfold Lower.NativeKernel.rawAnnularStrip DiskCovering.N28.Lower.Classification.AnnularRodRows.strip DiskCovering.N28.Lower.Classification.AnnularRodRows.outer DiskCovering.N28.Lower.Classification.AnnularRodRows.shell
    rw [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
  have haux : ∀ (rem i0 : Nat) (hle : i0 + rem = k) (acc : List (Nat × Nat × Nat)),
      (Lower.NativeKernel.rawAnnularFacesAux b k st rem i0
          ((List.ofFn g).take i0).sum acc).map (fun t => [t.1, t.2.1, t.2.2]) =
        acc.map (fun t => [t.1, t.2.1, t.2.2]) ++
          ((List.ofFn (DiskCovering.N28.Lower.Classification.AnnularRodRows.strip b g)).drop i0).flatten := by
    intro rem
    induction rem with
    | zero =>
      intro i0 hle acc
      have hi : i0 = k := by omega
      subst hi
      rw [List.drop_of_length_le (by simp)]
      simp [Lower.NativeKernel.rawAnnularFacesAux]
    | succ rem ih =>
      intro i0 hle acc
      have hi0 : i0 < k := by omega
      let f0 : Fin k := ⟨i0, hi0⟩
      unfold Lower.NativeKernel.rawAnnularFacesAux
      have htake : ((List.ofFn g).take (i0 + 1)).sum = ((List.ofFn g).take i0).sum + g f0 := by
        rw [List.take_succ_eq_append_getElem (by simp [hi0]), List.sum_append, List.sum_singleton]
        simp [f0]
      have hstep := ih (i0 + 1) (by omega)
        (acc ++ Lower.NativeKernel.rawAnnularStrip b k i0 ((List.ofFn g).take i0).sum (g f0))
      rw [htake] at hstep
      change (Lower.NativeKernel.rawAnnularFacesAux b k st rem (i0 + 1)
          (((List.ofFn g).take i0).sum + g f0)
          (acc ++ Lower.NativeKernel.rawAnnularStrip b k i0 ((List.ofFn g).take i0).sum (g f0))).map
          (fun t => [t.1, t.2.1, t.2.2]) = _
      rw [hstep, List.map_append, List.append_assoc]
      congr 1
      have hdrop : (List.ofFn (DiskCovering.N28.Lower.Classification.AnnularRodRows.strip b g)).drop i0 =
          DiskCovering.N28.Lower.Classification.AnnularRodRows.strip b g f0 :: (List.ofFn (DiskCovering.N28.Lower.Classification.AnnularRodRows.strip b g)).drop (i0 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi0])]
        simp [f0]
      rw [hdrop, List.flatten_cons, ← hstrip f0]
      rfl
  unfold Lower.NativeKernel.rawAnnularFaces DiskCovering.N28.Lower.Classification.AnnularRodRows.faces
  simpa using haux k 0 (by omega) []

private theorem checkRawAnnularRow_eq (b k : Nat) (f : Format) (hf : f = .b15 ∨ f = .b18)
    (r : Lower.NativeKernel.RawPriceRow) :
    Lower.NativeKernel.checkRawAnnularRow b k (formatCode f)
        (Lower.NativeKernel.rawCycle 0 b) (Lower.NativeKernel.rawCycle b b)
        (Lower.NativeKernel.rawCycle (2 * b) k) r =
      rowCheck b k f (fromRawPriceRow r) := by
  have hbase : Lower.NativeKernel.annularBase (formatCode f) r.key = base f r.key := by
    rcases hf with rfl | rfl
    · exact annularBase_eq_b15 r.key
    · exact annularBase_eq_b18 r.key
  have hstem : Lower.NativeKernel.annularStem (formatCode f) r.key = stem f r.key := by
    rcases hf with rfl | rfl
    · exact annularStem_eq_b15 r.key
    · exact annularStem_eq_b18 r.key
  unfold Lower.NativeKernel.checkRawAnnularRow rowCheck fromRawPriceRow
  rw [hbase, hstem]
  dsimp only
  cases hb : base f r.key
  · simp
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.all_map]
    congr 1
    funext q
    dsimp only [Function.comp_def]
    let g : Fin k → Nat := fun i => DiskCovering.N28.Lower.Classification.WordKey.digit k (stem f r.key) i.val
    let faces := Lower.NativeKernel.rawAnnularFaces b k (stem f r.key)
    have hfaces := rawAnnularFaces_toList b k (stem f r.key)
    cases q with
    | rod a c _ cn cd =>
      rw [Bool.eq_iff_iff]
      unfold Lower.NativeKernel.checkRawAnnularCharge fromRawCharge DiskCovering.N28.Lower.Classification.AnnularRodRows.test
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        rawRatEq_iff _ _ _ _ (by decide : 0 < 1), Int.cast_one, Nat.cast_one, div_one]
      apply and_congr Iff.rfl
      unfold Lower.NativeKernel.rawAnnularRod DiskCovering.N28.Lower.Classification.AnnularRodRows.rod DiskCovering.N28.Lower.Classification.AnnularRodRows.outer
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      apply or_congr Iff.rfl
      apply and_congr Iff.rfl
      have hidx : (DiskCovering.N28.Lower.Classification.AnnularRodRows.faces b g)[a.val - (2 * b + k)]? =
          (faces[a.val - (2 * b + k)]?).map (fun t => [t.1, t.2.1, t.2.2]) := by
        rw [← hfaces, List.getElem?_map, Array.getElem?_toList]
      rw [hidx]
      cases faces[a.val - (2 * b + k)]? with
      | none => simp
      | some t => simp [or_assoc]
    | diagonal a _ => rfl
    | lowerArea arcs _ _ _ =>
      simp only [Lower.NativeKernel.checkRawAnnularCharge, fromRawCharge, DiskCovering.N28.Lower.Classification.AnnularRodRows.test,
        rawArcs_beq_iff, rawCycle_eq]
    | upperArea arcs _ cn cd =>
      rw [Bool.eq_iff_iff]
      unfold Lower.NativeKernel.checkRawAnnularCharge fromRawCharge DiskCovering.N28.Lower.Classification.AnnularRodRows.test
      simp only [Bool.or_eq_true, Bool.and_eq_true, rawArcs_beq_iff, decide_eq_true_eq,
        rawCycle_eq, rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000)]
      have hc1 : (((54 - (b : Int)) * 129903810568 : Int) : ℚ) / (100000000000 : Nat) =
          (54 - (b : ℚ)) * DiskCovering.N28.Lower.Classification.AnnularRodRows.areaCap := by
        unfold DiskCovering.N28.Lower.Classification.AnnularRodRows.areaCap B16.LowDegree.ElevenShell.StarExclusion.triangleCap
        push_cast; ring
      have hc2 : (((54 - 2 * (b : Int) - (k : Int)) * 129903810568 : Int) : ℚ) / (100000000000 : Nat) =
          (54 - 2 * (b : ℚ) - (k : ℚ)) * DiskCovering.N28.Lower.Classification.AnnularRodRows.areaCap := by
        unfold DiskCovering.N28.Lower.Classification.AnnularRodRows.areaCap B16.LowDegree.ElevenShell.StarExclusion.triangleCap
        push_cast; ring
      rw [hc1, hc2]
    | equalPair _ _ _ _ _ _ | face _ _ _ _ _ _ _ | winding _ _ | lowerNorm _ _ _ _ | upperNorm _ _ _ _ | mixedArea _ _ _ _ _ | weightedArea _ _ _ _ _ =>
      rfl

@[no_expose] def blockCheckFast (b k : Nat) (f : Format) {ks : List Nat} (B : Block ks) : Bool :=
  match f with
  | .nine15 => B.rows.all (rowCheck b k f)
  | .b15 | .b18 =>
    match Lower.NativeKernel.checkAnnularBlockPayload b k (formatCode f) B.code.size B.code.encoded with
    | some ok => ok
    | none => B.rows.all (rowCheck b k f)

private theorem blockCheckFast_eq (b k : Nat) (f : Format) {ks : List Nat} (B : Block ks) :
    blockCheckFast b k f B = blockCheck b k f B := by
  have hfast (hf : f = .b15 ∨ f = .b18) :
      (match Lower.NativeKernel.checkAnnularBlockPayload b k (formatCode f) B.code.size B.code.encoded with
      | some ok => ok
      | none => B.rows.all (rowCheck b k f)) = blockCheck b k f B := by
    have hdec : DiskCovering.N28.Lower.Energy.Area.Network.decode B.code = some B.rows := by
      have hv := B.valid
      cases h : DiskCovering.N28.Lower.Energy.Area.Network.decode B.code with
      | none => simp [h] at hv
      | some rs =>
        have hr := B.rows_eq
        rw [h, Option.getD_some] at hr
        rw [hr]
    unfold blockCheck Lower.NativeKernel.checkAnnularBlockPayload
    cases hdc : Lower.NativeKernel.decodeCompact B.code.size B.code.encoded with
    | none => rfl
    | some values =>
      dsimp only [bind, Option.bind]
      by_cases hneg : values.getD 0 0 = -1
      · simp only [hneg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rawRows, hraw, hrows⟩ := decode_raw_of_decoded hdec hdc hneg
        rw [hraw, hrows]
        simp only [List.all_map]
        congr 1
        funext r
        exact checkRawAnnularRow_eq b k f hf r
      · have hne : (values.getD 0 0 != -1) = true := bne_iff_ne.mpr hneg
        simp only [hne, ↓reduceIte]
  cases f with
  | nine15 => rfl
  | b15 => exact hfast (Or.inl rfl)
  | b18 => exact hfast (Or.inr rfl)

@[csimp] theorem blockCheck_eq_fast : @blockCheck = @blockCheckFast := by
  funext b k f ks B
  exact (blockCheckFast_eq b k f B).symm

/-- A source key read in any rotation or reflection excludes that entire
original annulus. The diagram supplies the witness for each priced rod. -/
theorem excluded_row {b k : Nat} [NeZero b] [NeZero k] {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) {rev : Bool} (S : Reading k A.rim.size rev) (f : Format)
    (hb : C.count=b) (width : 2*b+k≤86) (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {ks : List Nat} (B : Block ks) (r : Row) (hr : r∈B.rows) (ok : rowCheck b k f r=true)
    (id : r.key=key f (appendDigits "" (word A S))) : False := by
  let g := fun i : Fin k => A.advance (S.map i)
  obtain ⟨O,H⟩ := actual_faces A S hb (NeZero.pos k) hQ ho
  have small (i : Fin k) : g i<208 := by
    have hinj : Function.Injective (A.ownerAt hQ (S.map i)) := by
      intro j l he
      have h := congrArg C.owner he
      rw [A.ownerAt_eq,A.ownerAt_eq] at h
      have hv := congrArg Fin.val ((A.star (S.map i)).vertex.injective h)
      apply Fin.ext
      change j.val+1=l.val+1 at hv
      omega
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin,hb] at h
    dsimp [g]
    omega
  have decode : (fun i : Fin k => DiskCovering.N28.Lower.Classification.WordKey.digit k (stem f r.key) i.val)=g := by
    funext i
    rw [id,(stem_key f _).1]
    exact DiskCovering.N28.Lower.Classification.WordKey.of_digits g small i
  have z := ok
  have yes : base f r.key=true := by rw [id]; exact (stem_key f _).2
  simp only [rowCheck,yes,Bool.not_true,Bool.false_or,decode] at z
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes r (B.checked_rows r hr) (DiskCovering.N28.Lower.Classification.AnnularRodRows.point A S O)
    (fun q hq => DiskCovering.N28.Lower.Classification.AnnularRodRows.physical A S O width hb hu hc H q (List.all_eq_true.mp z q hq))

theorem excluded {b k : Nat} [NeZero b] [NeZero k] {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) {rev : Bool} (S : Reading k A.rim.size rev) (f : Format)
    (hb : C.count=b) (width : 2*b+k≤86) (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hc : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {ks : List Nat} (B : Block ks) (r : Row) (hr : r∈B.rows) (ok : blockCheck b k f B=true)
    (id : r.key=key f (appendDigits "" (word A S))) : False :=
  excluded_row A S f hb width hQ ho hc hu B r hr (List.all_eq_true.mp ok r hr) id

end DiskCovering.N28.Lower.Classification.AnnularCheck
