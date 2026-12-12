module

public import DiskCovering.N27.Lower.Classification.CompactPrices
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Column-split `CompactStream` codecs for one-deep price certificates with
deterministic fixed-point inverse-trigonometric witness prediction.

Every decoded table, star tree, outer tree and joint tree is reconstructed
into the exact `OneDeepPriceChecker.Certificate` / `OneDeepFamily.Certificate`
types and verified by the original complete checkers (`check`). -/
namespace DiskCovering.N27.Lower.Classification.CompactPricesStream

open DiskCovering.Exact.Interval DiskCovering.Geometry.Circle.HarmonicCapTree DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker
open DiskCovering.Exact.Certificate DiskCovering.Exact.Certificate.CompactStream

def trigScale : ℕ := 1000000000000000
def trigHalf : ℕ := 500000000000000

@[inline] def intAngle (v : Int) : Option ℚ :=
  if v < 0 then none else some ((v.toNat : ℚ) / (1000000000 : ℚ))

def acosPredFromScaled (c0 : ℕ) : ℕ :=
  if trigScale ≤ c0 then 0
  else
    let c1 := Nat.sqrt ((trigScale + c0) * trigHalf)
    let c2 := Nat.sqrt ((trigScale + c1) * trigHalf)
    let c3 := Nat.sqrt ((trigScale + c2) * trigHalf)
    let s := Nat.sqrt ((trigScale - c3) * trigHalf) + 1
    let s2 := s * s / trigScale + 1
    let t1 := s
    let p3 := s * s2 / trigScale + 1; let t3 := p3 / 6 + 1
    let p5 := p3 * s2 / trigScale + 1; let t5 := 3 * p5 / 40 + 1
    let p7 := p5 * s2 / trigScale + 1; let t7 := 5 * p7 / 112 + 1
    let p9 := p7 * s2 / trigScale + 1; let t9 := 35 * p9 / 1152 + 1
    let p11 := p9 * s2 / trigScale + 1; let t11 := 63 * p11 / 2816 + 1
    let p13 := p11 * s2 / trigScale + 1; let t13 := 231 * p13 / 13312 + 1
    let tot := 16 * (t1 + t3 + t5 + t7 + t9 + t11 + t13)
    (tot + 999999) / 1000000

def acosPredNat (q : ℚ) : ℕ :=
  if q ≤ 0 then 0
  else if 1 ≤ q then 0
  else acosPredFromScaled (q.num.toNat * trigScale / q.den)

def asinPredNat (q : ℚ) : ℕ :=
  if q ≤ 0 then 0
  else if 1 ≤ q then 1570796327
  else
    let qUp := (q.num.toNat * trigScale + q.den - 1) / q.den
    if trigScale ≤ qUp then 1570796327
    else acosPredFromScaled (Nat.sqrt (trigScale * trigScale - qUp * qUp))

def capPredNat (radius tlo thi : ℚ) : ℕ :=
  let r2m1 := radius * radius - 1
  if r2m1 ≤ 0 then
    let c1 := (radius * radius + tlo * tlo - 1) / (2 * radius * tlo)
    let c2 := (radius * radius + thi * thi - 1) / (2 * radius * thi)
    acosPredNat (min c1 c2)
  else if tlo * tlo ≤ r2m1 ∧ r2m1 ≤ thi * thi then
    let q := r2m1 / (radius * radius)
    if q ≤ 0 then acosPredFromScaled 0
    else if 1 ≤ q then 0
    else acosPredFromScaled (Nat.sqrt (q.num.toNat * (trigScale * trigScale) / q.den))
  else if thi * thi < r2m1 then
    acosPredNat ((radius * radius + thi * thi - 1) / (2 * radius * thi))
  else
    acosPredNat ((radius * radius + tlo * tlo - 1) / (2 * radius * tlo))

structure BaseStreams where
  angLens : CompactStream.Payload
  angVals : CompactStream.Payload
  ownA : CompactStream.Payload
  ownIdx : CompactStream.Payload
  stMeta : CompactStream.Payload
  stHas : CompactStream.Payload
  stTags : CompactStream.Payload
  stADiff : CompactStream.Payload
  outAndAux : CompactStream.Payload

structure JointStreams where
  jTags : CompactStream.Payload
  epTags : CompactStream.Payload
  epADiff : CompactStream.Payload
  comDiff : CompactStream.Payload
  shIdx : CompactStream.Payload
  owIdx : CompactStream.Payload
  stIdx : CompactStream.Payload

structure BasePayload where
  angles : Array (List ℚ)
  owners : Array OwnerCertificate
  stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate
  outer : OuterTree
  auxiliary : List ℚ

def decodeAngles (lens vals : Array Int) : Option (Array (List ℚ)) := Id.run do
  let mut out := Array.emptyWithCapacity lens.size
  let mut vp : ℕ := 0
  for i in [0:lens.size] do
    let kInt := lens[i]!
    if kInt < 0 then return none
    let k := kInt.toNat
    if vp + k > vals.size then return none
    let mut xs : List ℚ := []
    for j in [0:k] do
      let v := vals[vp + (k - 1 - j)]!
      if v < 0 then return none
      xs := ((v.toNat : ℚ) / (1000000000 : ℚ)) :: xs
    vp := vp + k
    out := out.push xs
  if vp != vals.size then return none
  return some out

def decodeOwners (oa oidx : Array Int) (angles : Array (List ℚ)) :
    Option (Array OwnerCertificate) := Id.run do
  if oa.size != oidx.size then return none
  let mut out := Array.emptyWithCapacity oa.size
  for i in [0:oa.size] do
    let a := oa[i]!
    let idx := oidx[i]!
    if a < 0 || idx < 0 then return none
    let some rad := angles[idx.toNat]? | return none
    out := out.push ⟨(a.toNat : ℚ) / (1000000000 : ℚ), rad⟩
  return some out

def readStarTreeAux (tags adiffs : Array Int) :
    ℕ → ℕ → ℕ → Bounds → Option (Tree × ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, tp, ap, box => do
      let tag ← tags[tp]?
      if tag = 3 then
        let (l, tp1, ap1) ← readStarTreeAux tags adiffs fuel (tp + 1) ap (leftHalf box)
        let (r, tp2, ap2) ← readStarTreeAux tags adiffs fuel tp1 ap1 (rightHalf box)
        pure (.split l r, tp2, ap2)
      else if tag = 0 ∨ tag = 1 ∨ tag = 2 then do
        let d ← adiffs[ap]?
        let sbox := if tag = 0 then box
          else if tag = 1 then pointBounds box.hi
          else pointBounds box.lo
        let pred := acosPredNat (sbox.lo / 2)
        let ang ← intAngle (Int.ofNat pred + d)
        let mode : Mode := if tag = 0 then .direct else if tag = 1 then .increasing else .decreasing
        pure (.leaf mode (DiskCovering.N27.Lower.Classification.CompactPrices.valueAt sbox ang), tp + 1, ap + 1)
      else none

def decodeStars (r : Row) (metaArr hasArr tags adiffs : Array Int) :
    Option (Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) := do
  if metaArr.size % 6 ≠ 0 then none
  else
    let nst := metaArr.size / 6
    if hasArr.size ≠ 4 * nst then none
    else
      let rec go (rem i tp ap : ℕ) (acc : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) :
          Option (Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate × ℕ × ℕ) :=
        match rem with
        | 0 => pure (acc, tp, ap)
        | rem' + 1 => do
          let base := 6 * i
          let aNum := metaArr[base]!
          let aDen := metaArr[base + 1]!
          let bNum := metaArr[base + 2]!
          let bDen := metaArr[base + 3]!
          let cNum := metaArr[base + 4]!
          let cDen := metaArr[base + 5]!
          if aDen ≤ 0 ∨ bDen ≤ 0 ∨ cDen ≤ 0 then none
          else
            let sh : Bounds := ⟨(aNum : ℚ) / (aDen : ℚ), (bNum : ℚ) / (bDen : ℚ)⟩
            let bd : ℚ := (cNum : ℚ) / (cDen : ℚ)
            let boxes := DiskCovering.N27.Lower.Classification.OneDeepStarChecker.branchBox r sh
            let h0 := hasArr[4 * i]!
            let (b0, tp, ap) ← if h0 = 0 then pure (none, tp, ap) else if h0 = 1 then do
              let (t, tp', ap') ← readStarTreeAux tags adiffs 128 tp ap (boxes 0)
              pure (some t, tp', ap') else none
            let h1 := hasArr[4 * i + 1]!
            let (b1, tp, ap) ← if h1 = 0 then pure (none, tp, ap) else if h1 = 1 then do
              let (t, tp', ap') ← readStarTreeAux tags adiffs 128 tp ap (boxes 1)
              pure (some t, tp', ap') else none
            let h2 := hasArr[4 * i + 2]!
            let (b2, tp, ap) ← if h2 = 0 then pure (none, tp, ap) else if h2 = 1 then do
              let (t, tp', ap') ← readStarTreeAux tags adiffs 128 tp ap (boxes 2)
              pure (some t, tp', ap') else none
            let h3 := hasArr[4 * i + 3]!
            let (b3, tp, ap) ← if h3 = 0 then pure (none, tp, ap) else if h3 = 1 then do
              let (t, tp', ap') ← readStarTreeAux tags adiffs 128 tp ap (boxes 3)
              pure (some t, tp', ap') else none
            go rem' (i + 1) tp ap (acc.push ⟨sh, bd, ![b0, b1, b2, b3]⟩)
      let (acc, tpEnd, apEnd) ← go nst 0 0 0 (Array.emptyWithCapacity nst)
      if tpEnd = tags.size ∧ apEnd = adiffs.size then some acc else none

def readOuterAux (oa : Array Int) (owners : Array OwnerCertificate) :
    ℕ → ℕ → Option (OuterTree × ℕ)
  | 0, _ => none
  | fuel + 1, pos => do
      let tag ← oa[pos]?
      if tag = 0 then
        let idx ← oa[pos + 1]?
        if idx < 0 then none
        else do
          let ow ← owners[idx.toNat]?
          pure (.leaf ow, pos + 2)
      else if tag = 1 then
        let (l, p1) ← readOuterAux oa owners fuel (pos + 1)
        let (r, p2) ← readOuterAux oa owners fuel p1
        pure (.split l r, p2)
      else none

def decodeOutAndAux (oa : Array Int) (owners : Array OwnerCertificate) :
    Option (OuterTree × List ℚ) := do
  let (outer, pos) ← readOuterAux oa owners 128 0
  let naux ← oa[pos]?
  if naux < 0 then none
  else
    let k := naux.toNat
    if pos + 1 + k ≠ oa.size then none
    else
      let rec go (j : ℕ) (acc : List ℚ) : Option (List ℚ) :=
        match j with
        | 0 => pure acc
        | j' + 1 => do
            let v := oa[pos + 1 + j']!
            let q ← intAngle v
            go j' (q :: acc)
      let aux ← go k []
      pure (outer, aux)

def decodeBase (r : Row) (b : BaseStreams) : Option BasePayload := do
  let angles ← decodeAngles (← b.angLens.decode) (← b.angVals.decode)
  let owners ← decodeOwners (← b.ownA.decode) (← b.ownIdx.decode) angles
  let stars ← decodeStars r (← b.stMeta.decode) (← b.stHas.decode)
    (← b.stTags.decode) (← b.stADiff.decode)
  let (outer, auxiliary) ← decodeOutAndAux (← b.outAndAux.decode) owners
  pure ⟨angles, owners, stars, outer, auxiliary⟩

def readJointAux (angles : Array (List ℚ)) (owners : Array OwnerCertificate)
    (m : ℕ) (jt ept epd cd sh ow st : Array Int) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bounds → Bounds →
    Option (JointTree × ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, jPos, epPos, epdPos, leafPos, obox, tbox => do
      let tag ← jt[jPos]?
      if tag = 0 then
        pure (.empty, jPos + 1, epPos, epdPos, leafPos)
      else if tag = 1 then
        let eptag ← ept[epPos]?
        let (ep, epdPos') ←
          if eptag = 0 then do
            let d ← epd[epdPos]?
            let a ← intAngle (Int.ofNat (asinPredNat (1 / tbox.lo)) + d)
            pure (.asin a, epdPos + 1)
          else if eptag = 1 then do
            let d ← epd[epdPos]?
            let a ← intAngle (Int.ofNat (capPredNat (obox.lo - 1) tbox.lo tbox.hi) + d)
            pure (.acos a, epdPos + 1)
          else if eptag = 2 then do
            let d1 ← epd[epdPos]?
            let d2 ← epd[epdPos + 1]?
            let a1 ← intAngle (Int.ofNat (asinPredNat (1 / tbox.lo)) + d1)
            let a2 ← intAngle (Int.ofNat (capPredNat (obox.lo - 1) tbox.lo tbox.hi) + d2)
            pure (.mixed a1 a2, epdPos + 2)
          else none
        let cdiff ← cd[leafPos]?
        let comAng ← intAngle
          (Int.ofNat (asinPredNat (DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.commonArgument m obox)) + cdiff)
        let shI ← sh[leafPos]?
        let owI ← ow[leafPos]?
        let stI ← st[leafPos]?
        if shI < 0 ∨ owI < 0 ∨ stI < 0 then none
        else do
          let shAngs ← angles[shI.toNat]?
          let owCert ← owners[owI.toNat]?
          pure (.leaf ⟨ep, comAng, shAngs, owCert, stI.toNat⟩,
                jPos + 1, epPos + 1, epdPos', leafPos + 1)
      else if tag = 2 then do
        let (l, jp1, epp1, epdp1, lp1) ←
          readJointAux angles owners m jt ept epd cd sh ow st fuel
            (jPos + 1) epPos epdPos leafPos (leftHalf obox) tbox
        let (r, jp2, epp2, epdp2, lp2) ←
          readJointAux angles owners m jt ept epd cd sh ow st fuel
            jp1 epp1 epdp1 lp1 (rightHalf obox) tbox
        pure (.ownerSplit l r, jp2, epp2, epdp2, lp2)
      else if tag = 3 then do
        let (l, jp1, epp1, epdp1, lp1) ←
          readJointAux angles owners m jt ept epd cd sh ow st fuel
            (jPos + 1) epPos epdPos leafPos obox (leftHalf tbox)
        let (r, jp2, epp2, epdp2, lp2) ←
          readJointAux angles owners m jt ept epd cd sh ow st fuel
            jp1 epp1 epdp1 lp1 obox (rightHalf tbox)
        pure (.shellSplit l r, jp2, epp2, epdp2, lp2)
      else none

def decodeJointTree (angles : Array (List ℚ)) (owners : Array OwnerCertificate)
    (m : ℕ) (js : JointStreams) : Option JointTree := do
  let jt ← js.jTags.decode
  let ept ← js.epTags.decode
  let epd ← js.epADiff.decode
  let cd ← js.comDiff.decode
  let sh ← js.shIdx.decode
  let ow ← js.owIdx.decode
  let st ← js.stIdx.decode
  let (tree, jp, epp, epdp, lp) ←
    readJointAux angles owners m jt ept epd cd sh ow st 128 0 0 0 0 ownerBox shellBox
  if jp = jt.size ∧ epp = ept.size ∧ epdp = epd.size ∧
     lp = cd.size ∧ lp = sh.size ∧ lp = ow.size ∧ lp = st.size then
    some tree
  else none

def decodeRow (r : Row) (b : BaseStreams) (j0 : JointStreams)
    (j1 : Option JointStreams) : Option DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate := do
  let bp ← decodeBase r b
  if !bp.auxiliary.isEmpty then none
  else do
    let single ← decodeJointTree bp.angles bp.owners 1 j0
    let double ← match j1 with
      | none => pure none
      | some js1 => do pure (some (← decodeJointTree bp.angles bp.owners 2 js1))
    pure ⟨bp.stars, single, double, bp.outer⟩

def decodeFamily (f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family) (b : BaseStreams)
    (js : Fin 4 → Option JointStreams) : Option DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate := do
  let bp ← decodeBase f.base b
  let t0 ← match js 0 with | none => pure none | some j => some <$> decodeJointTree bp.angles bp.owners 1 j
  let t1 ← match js 1 with | none => pure none | some j => some <$> decodeJointTree bp.angles bp.owners 2 j
  let t2 ← match js 2 with | none => pure none | some j => some <$> decodeJointTree bp.angles bp.owners 3 j
  let t3 ← match js 3 with | none => pure none | some j => some <$> decodeJointTree bp.angles bp.owners 4 j
  pure ⟨bp.stars, ![t0, t1, t2, t3], bp.outer, bp.auxiliary⟩

def checkRow (r : Row) (b : BaseStreams) (j0 : JointStreams)
    (j1 : Option JointStreams) : Bool :=
  match decodeRow r b j0 j1 with
  | none => false
  | some c => c.check r

def checkFamily (f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family) (b : BaseStreams)
    (js : Fin 4 → Option JointStreams) : Bool :=
  match decodeFamily f b js with
  | none => false
  | some c => c.check f

theorem row_sound {r : Row} {b : BaseStreams} {j0 : JointStreams} {j1 : Option JointStreams}
    (h : checkRow r b j0 j1 = true) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate, c.check r = true := by
  unfold checkRow at h
  cases hc : decodeRow r b j0 j1 with
  | none => simp [hc] at h
  | some c => exact ⟨c, by simpa only [hc] using h⟩

theorem family_sound {f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family} {b : BaseStreams}
    {js : Fin 4 → Option JointStreams}
    (h : checkFamily f b js = true) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate, c.check f = true := by
  unfold checkFamily at h
  cases hc : decodeFamily f b js with
  | none => simp [hc] at h
  | some c => exact ⟨c, by simpa only [hc] using h⟩

/-! ## Split-module verification helpers (for large multi-shard families) -/

def checkBaseOnly (f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family) (b : BaseStreams) : Bool :=
  match decodeBase f.base b with
  | none => false
  | some bp =>
      f.base.analyticCheck &&
      (List.finRange bp.stars.size).all (fun i => (bp.stars[i]).check f.base) &&
      bp.outer.check f.base ownerBox &&
      (DiskCovering.N27.Lower.Classification.OneDeepAuxiliary.checkRadial f.base.radial bp.auxiliary &&
        decide (radialUpper f.base.radial bp.auxiliary ≤ f.auxiliaryLimit))

def checkBranchOnly (f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family) (b : BaseStreams) (i : Fin 4)
    (js : Option JointStreams) : Bool :=
  if f.active i then
    match decodeBase f.base b, js with
    | some bp, some s =>
        match decodeJointTree bp.angles bp.owners (DiskCovering.N27.Lower.Classification.OneDeepFamily.multiplicity i) s with
        | none => false
        | some tree =>
            decide (0 ≤ f.mixes i ∧ f.mixes i ≤ 1) &&
            tree.check (f.offer i) bp.stars (DiskCovering.N27.Lower.Classification.OneDeepFamily.multiplicity i) ownerBox shellBox
    | _, _ => false
  else true

theorem family_split_sound {f : DiskCovering.N27.Lower.Classification.OneDeepFamily.Family} {b : BaseStreams}
    {js : Fin 4 → Option JointStreams}
    (hbase : checkBaseOnly f b = true)
    (h0 : checkBranchOnly f b 0 (js 0) = true)
    (h1 : checkBranchOnly f b 1 (js 1) = true)
    (h2 : checkBranchOnly f b 2 (js 2) = true)
    (h3 : checkBranchOnly f b 3 (js 3) = true) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate, c.check f = true := by
  unfold checkBaseOnly at hbase
  cases hdec : decodeBase f.base b with
  | none => simp [hdec] at hbase
  | some bp =>
    rw [hdec] at hbase
    dsimp only at hbase
    obtain ⟨habc, hde⟩ := Bool.and_eq_true_iff.mp hbase
    obtain ⟨hab, houter⟩ := Bool.and_eq_true_iff.mp habc
    obtain ⟨ha, hstars⟩ := Bool.and_eq_true_iff.mp hab
    obtain ⟨haux, hlim⟩ := Bool.and_eq_true_iff.mp hde
    have hbr : ∀ i : Fin 4, checkBranchOnly f b i (js i) = true := by
      intro i; fin_cases i <;> assumption
    let trees : Fin 4 → Option JointTree := fun i =>
      if f.active i then
        match js i with
        | none => none
        | some s => decodeJointTree bp.angles bp.owners (DiskCovering.N27.Lower.Classification.OneDeepFamily.multiplicity i) s
      else none
    have hfin : (List.finRange 4).all (DiskCovering.N27.Lower.Classification.OneDeepFamily.branchCheck f
        ⟨bp.stars, trees, bp.outer, bp.auxiliary⟩) = true := by
      rw [List.all_eq_true]
      intro i _
      have hi := hbr i
      unfold checkBranchOnly at hi
      unfold DiskCovering.N27.Lower.Classification.OneDeepFamily.branchCheck
      by_cases hact : f.active i = true
      · simp only [hact, ↓reduceIte, trees, hdec] at hi ⊢
        cases hjs : js i with
        | none => simp [hjs] at hi
        | some s =>
          simp only [hjs] at hi ⊢
          exact hi
      · have hactF : f.active i = false := Bool.eq_false_iff.mpr hact
        simp [hactF]
    exact ⟨⟨bp.stars, trees, bp.outer, bp.auxiliary⟩, by
      simp only [OneDeepFamily.Certificate.check, Bool.and_eq_true]
      exact ⟨⟨⟨⟨ha, hstars⟩, hfin⟩, houter⟩, ⟨haux, hlim⟩⟩⟩

end DiskCovering.N27.Lower.Classification.CompactPricesStream
