module

public import DiskCovering.N30.Lower.B18.K9.Shell.Table
public import DiskCovering.N30.Lower.B18.Planar.OriginalAngle
meta import DiskCovering.N30.Lower.B18.K9.Shell.Table
meta import DiskCovering.N30.Lower.B18.Planar.OriginalAngle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Four.B18Actual.FourMount
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)
open DiskCovering.Geometry.Circle (mirror)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice K9.Shell.B18Actual.NineSource

/-- Three possible zero ports, the four unoriented positions of the four-step block,
and the three valid positions of the original ear in that block. -/
structure Mount where
  bank : Bank
  zeroPort : Fin 3
  back : Bool
  offset : Fin 3

def flipMod (n origin : Nat) (back : Bool) (i : Nat) :=
  if back then (origin+n-i%n)%n else (origin+i)%n

def zero (m : Mount) := 3 * m.zeroPort.val
def four (m : Mount) := flipMod 9 (zero m) m.back (m.bank.val+1)
def word (m : Mount) (i : Fin 9) := if i.val=zero m then 0 else if i.val=four m then 4 else 2
def binding (m : Mount) := neutral (four m+1) (if m.back then 2-m.offset.val else m.offset.val)
def raw (m : Mount) := sourceFor 3 3 (binding m) (word m)
def canonical (m : Mount) : Mount := ⟨m.bank,0,false,m.offset⟩
def firstOwner (m : Mount) := «prefix» (word m) (zero m + if m.back then 1 else 0)
def firstPin (m : Mount) : Fin 18 := Fin.ofNat 18 (firstOwner m + if m.back then 17 else 0)

def siteImage (m : Mount) (v : Nat) : Nat :=
  if v<18 then flipMod 18 (firstPin m).val m.back v
  else if v<36 then 18+flipMod 18 (firstOwner m) m.back (v-18)
  else if v<45 then 36+flipMod 9 (zero m) m.back (v-36)
  else 45+flipMod 3 (m.zeroPort.val + if m.back then 2 else 0) m.back (v-45)

def image (m : Mount) (v : Nat) : Nat :=
  if v<48 then siteImage m v else
    let row := (((raw (canonical m))[v-48]?).getD []).map (siteImage m)
    48 + (raw m).findIdx (fun f => f.toFinset == row.toFinset)

def path (m : Mount) (j : Fin 7) : Fin 88 :=
  let f := m.bank.val+1
  let a := «prefix» (word (canonical m)) f
  let b := (a+4)%18
  let nodes : List Nat := [(a+17)%18, 18+a, 66+(f-1)%9, 36+f, 66+f, 18+b, b]
  Fin.ofNat 88 (nodes.getD j.val 0)

private def Check (m : Mount) : Prop :=
  (∀ i : Fin 18, image m (DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.pin i).val = (Planar.B18Actual.OriginalAngle.shift (firstPin m) m.back i).val) ∧
  (∀ i : Wires m.bank, (image m (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.edges m.bank i).1.val, image m (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.edges m.bank i).2.val) ∈ wireRows (raw m)) ∧
  path m 0 = DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.pin (DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.src (DiskCovering.N30.Lower.B18.Four.B18Actual.FourAngle.cut m.bank)) ∧
  path m (Fin.last 6) = DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.pin (DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.dst (DiskCovering.N30.Lower.B18.Four.B18Actual.FourAngle.cut m.bank)) ∧
  (∀ i : Fin 6,
    let a := image m (path m i.castSucc).val
    let b := image m (path m i.succ).val
    (a,b) ∈ wireRows (raw m) ∨ (b,a) ∈ wireRows (raw m))

private instance (m : Mount) : Decidable (Check m) := by unfold Check; infer_instance

private theorem checked (m : Mount) : Check m := by
  have all : ∀ (k : Bank) (z : Fin 3) (b : Bool) (h : Fin 3), Check ⟨k,z,b,h⟩ := by native_decide
  cases m with | mk k z b h => exact all k z b h

theorem table_excluded {n : Nat} {D : RadialStrictVoronoiCover n radius} {hb : D.B = 18}
    (m : Mount) (A : Table D hb (raw m)) : False := by
  obtain ⟨pins, valid, firstNode, lastNode, walk⟩ := checked m
  let z := fun j : Fin 88 => Planar.B18Actual.OriginalAngle.mirror m.back (A.point (image m j.val))
  let s := A.start + firstPin m
  obtain ⟨x, anchorPhase, hg, hG⟩ := Planar.B18Actual.OriginalAngle.ordered D hb s m.back
  have anchors (i : Fin 18) : z (DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.pin i) = boundaryPoint (x i) := by
    change Planar.B18Actual.OriginalAngle.mirror m.back (A.point (image m (DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.pin i).val)) = _
    rw [pins i, A.pin_point]
    have agree : A.pinIndex (Planar.B18Actual.OriginalAngle.shift (firstPin m) m.back i) =
        (Planar.B18Actual.OriginalAngle.shift s m.back i).cast hb.symm := by
      unfold K9.Shell.B18Actual.NineSource.Table.pinIndex s Planar.B18Actual.OriginalAngle.shift
      cases m.back <;> simp <;> abel
    rw [agree]
    exact anchorPhase i
  have original (i : Wires m.bank) : sqDist (z (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.edges m.bank i).1) (z (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.edges m.bank i).2) ≤ D.rho^2 := by
    change sqDist (Planar.B18Actual.OriginalAngle.mirror _ _) (Planar.B18Actual.OriginalAngle.mirror _ _) ≤ _
    rw [Planar.B18Actual.OriginalAngle.mirror_dist]
    exact A.wire_bound (image m (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.edges m.bank i).1.val,image m (DiskCovering.N30.Lower.B18.Four.B18Actual.FourPrice.edges m.bank i).2.val) (valid i)
  have small (i : Fin 6) : length (vsub (z (path m i.castSucc)) (z (path m i.succ))) ≤ D.rho := by
    let a := image m (path m i.castSucc).val
    let b := image m (path m i.succ).val
    have rawBound : sqDist (A.point a) (A.point b) ≤ D.rho^2 := by
      rcases walk i with f | r
      · exact A.wire_bound (a,b) f
      · have reverse := A.wire_bound (b,a) r
        have swap : sqDist (A.point a) (A.point b) = sqDist (A.point b) (A.point a) := by
          simp [sqDist]; ring
        rw [swap]
        exact reverse
    have sq : length (vsub (z (path m i.castSucc)) (z (path m i.succ))) ^ 2 ≤ D.rho^2 := by
      rw [length_sq]
      change sqDist (Planar.B18Actual.OriginalAngle.mirror _ _) (Planar.B18Actual.OriginalAngle.mirror _ _) ≤ _
      rw [Planar.B18Actual.OriginalAngle.mirror_dist]
      exact rawBound
    nlinarith [D.radius_nonneg, length_nonneg (vsub (z (path m i.castSucc)) (z (path m i.succ)))]
  have six := DiskCovering.Geometry.FiniteComplex.FiniteRodArc.fin_rodPath_distance (fun j : Fin 7 => z (path m j)) D.rho small
  change length (vsub (z (path m 0)) (z (path m (Fin.last 6)))) ≤ 6*D.rho at six
  rw [firstNode,lastNode] at six
  exact DiskCovering.N30.Lower.B18.Four.B18Actual.FourCircle.excludes m.bank z x D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le
    hg hG anchors original six

/-- An original nine-shell 3+3+3 marking carrying this receiver word and this actual
ear cannot occur. The two hypotheses refer to the original ports of the strict diagram. -/
theorem excluded {ρ : ℝ} {M : StrictModel ρ}
    {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size = 9}
    (T : Marking M P hk 3 3) (whole : originalBlock M.root = interiorSites M.diagram.center)
    (hb : M.diagram.B = 18) (one : ears M.diagram = 1) (m : Mount)
    (receivers : K9.Shell.B18Actual.NineRing.word T whole = word m)
    (actualEar : JumpWord T whole (binding m)) : False := by
  have A := original_table T whole hb (show K9.Shell.B18Actual.NineSource.Shape 3 3 by unfold K9.Shell.B18Actual.NineSource.Shape; decide)
    (show ears M.diagram ≤ 1 by omega) (binding m) rfl rfl actualEar
  rw [receivers] at A
  exact table_excluded m A

private theorem choose_mount : ∀ (z : Fin 3) (f : Fin 9) (p : Fin 3), f.val ≠ 3*z.val →
    ∃ (k : Bank) (b : Bool) (h : Fin 3),
      four ⟨k,z,b,h⟩ = f.val ∧ binding ⟨k,z,b,h⟩ = neutral (f.val+1) p.val := by
  native_decide

/-- A single zero at one of the three deep ports, a four-step block carrying the
true double jump, and seven ordinary two-step blocks determine one of the four prices. -/
theorem original_four_excluded {ρ : ℝ} {M : StrictModel ρ}
    {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size = 9}
    (T : Marking M P hk 3 3) (whole : originalBlock M.root = interiorSites M.diagram.center)
    (hb : M.diagram.B = 18) (one : ears M.diagram = 1) (z : Fin 3) (f : Fin 9)
    (distinct : f.val ≠ 3*z.val)
    (wordAt : ∀ i : Fin 9, K9.Shell.B18Actual.NineRing.word T whole i =
      if i.val=3*z.val then 0 else if i=f then 4 else 2)
    (ear : ∃ j : Fin (B15.PositiveCells.ShellFan.width M P whole (K9.Shell.B18Actual.NineRing.shell T f.val)),
      Classification.EighteenFan.OuterPairs.jump M P whole (K9.Shell.B18Actual.NineRing.shell T f.val) j = 2) : False := by
  obtain ⟨b, _, _, _, jumps, good⟩ := physical_cut_valid T whole (show ears M.diagram ≤ 1 by omega)
  obtain ⟨j, double⟩ := ear
  have atEar := jumps f j
  rw [double] at atEar
  have hit : b.mark=f.val+1 ∧ b.offset=j.val := by
    by_contra bad
    rw [ite_eq_right bad] at atEar
    contradiction
  have marked : cutAt b f = some b.offset := by simp [cutAt,hit.1]
  have fits := good f b.offset marked
  have high : K9.Shell.B18Actual.NineRing.word T whole f = 4 := by simpa [distinct] using wordAt f
  let pos : Fin 3 := ⟨b.offset,by omega⟩
  obtain ⟨k,back,h,fourEq,cutEq⟩ := choose_mount z f pos distinct
  let m : Mount := ⟨k,z,back,h⟩
  have wEq : K9.Shell.B18Actual.NineRing.word T whole = word m := by
    funext i
    change K9.Shell.B18Actual.NineRing.word T whole i = if i.val=3*z.val then 0 else if i.val=four m then 4 else 2
    rw [wordAt,show four m=f.val from fourEq]
    by_cases same : i=f
    · simp [same]
    · have ne : i.val≠f.val := fun eq => same (Fin.ext eq)
      simp [same,ne]
  have forCut : JumpWord T whole (binding m) := by
    intro i q
    rw [jumps i q, show binding m=neutral (f.val+1) pos.val from cutEq]
    simp only [neutral,hit.1,pos]
    rfl
  exact excluded T whole hb one m wEq forCut

end DiskCovering.N30.Lower.B18.Four.B18Actual.FourMount
