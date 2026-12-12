module

public import DiskCovering.N27.Lower.Residual.CompetitorGeometry
public import DiskCovering.Energy.Graph.CyclicAngleTransport

@[expose] public section

/-!
# Turn-domain consumption of the shared cyclic-angle certificate

The finite certificate is exactly `Exact.CyclicAngleTransport.Data`; there is
no second rotation/reflection checker. Its general prefix identity is applied
to the actual cyclic gaps, whose sum is one turn. All endpoints of the source
domain are retained. Centers, anchors and common witnesses undergo one common
plane isometry.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseFrame

open scoped BigOperators
open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open Energy.Graph.Exact.CyclicAngleTransport

noncomputable section

def prefixAt {B : ℕ} (gap : Fin B → ℝ) (count : ℕ) : ℝ :=
  ∑ k, if k.val<count then gap k else 0

theorem prefixAt_zero {B : ℕ} (gap : Fin B → ℝ) : prefixAt gap 0=0 := by
  simp [prefixAt]

theorem prefixAt_full {B : ℕ} (gap : Fin B → ℝ) : prefixAt gap B=∑ k,gap k := by
  simp [prefixAt]

theorem prefixAt_succ {B : ℕ} (gap : Fin B → ℝ) (count : ℕ) (hcount : count<B) :
    prefixAt gap (count+1)=prefixAt gap count+gap ⟨count,hcount⟩ := by
  have hsplit (k : Fin B) : (if k.val<count+1 then gap k else 0) =
      (if k.val<count then gap k else 0)+(if k.val=count then gap k else 0) := by
    by_cases hlt : k.val<count
    · have hlt' : k.val<count+1 := by omega
      have hne : k.val≠count := by omega
      simp [hlt,hlt',hne]
    · by_cases he : k.val=count
      · simp [he]
      · have hn : ¬ k.val<count+1 := by omega
        simp [hlt,he,hn]
  have hsingle : (∑ k : Fin B, if k.val=count then gap k else 0)=gap ⟨count,hcount⟩ := by
    have hs (k : Fin B) : k.val = count ↔ k = ⟨count,hcount⟩ :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [hs]
    simp
  unfold prefixAt
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,hsingle]

theorem prefix_eq_prefixAt {B : ℕ} (gap : Fin B → ℝ) (i : Fin B) :
    Energy.Graph.Exact.CyclicAngleTransport.anglePrefix gap i=prefixAt gap i.val := by
  change (∑ k : Fin B, if 0 ≤ k.val ∧ k.val < i.val then gap k else 0) = _
  simp [prefixAt]

def gaps {B : ℕ} (turn : Fin B → ℝ) (i : Fin B) : ℝ :=
  forwardSpan turn i (SourcePathDomain.Cyclic.next i)

theorem next_castSucc {n : ℕ} (i : Fin n) :
    SourcePathDomain.Cyclic.next i.castSucc=i.succ := by
  apply Fin.ext
  simp [SourcePathDomain.Cyclic.next,Nat.mod_eq_of_lt (show i.val+1<n+1 by omega)]

theorem prefix_gaps {n : ℕ} (turn : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    prefixAt (gaps turn) i.val=turn i-turn 0 := by
  refine Fin.induction ?_ ?_ i
  · simp [prefixAt_zero]
  · intro j ih
    rw [show j.succ.val=j.val+1 by rfl,
      prefixAt_succ (gaps turn) j.val j.castSucc.isLt]
    have hj : (⟨j.val,j.castSucc.isLt⟩ : Fin (n+1))=j.castSucc := rfl
    rw [hj]
    change prefixAt (gaps turn) j.castSucc.val+gaps turn j.castSucc=_
    rw [ih]
    have hw : ¬ j.succ.val<j.castSucc.val := by simp
    simp only [gaps,next_castSucc,forwardSpan,wrap,hw,ite_false,Rat.cast_zero,add_zero]
    ring

theorem gaps_sum {n : ℕ} (hn : 0<n) (turn : Fin (n+1) → ℝ) :
    ∑ i,gaps turn i=1 := by
  have hp := prefixAt_succ (gaps turn) n (by omega : n<n+1)
  have hl : (⟨n,by omega⟩ : Fin (n+1))=Fin.last n := rfl
  have hprefix := prefix_gaps turn (Fin.last n)
  change prefixAt (gaps turn) n=turn (Fin.last n)-turn 0 at hprefix
  rw [prefixAt_full,hl,hprefix] at hp
  have hnext : SourcePathDomain.Cyclic.next (Fin.last n)=(0 : Fin (n+1)) := by
    apply Fin.ext
    simp [SourcePathDomain.Cyclic.next]
  have hwrap : wrap (Fin.last n) (0 : Fin (n+1))=1 := by simp [wrap,hn]
  have hlast : gaps turn (Fin.last n)=turn 0-turn (Fin.last n)+1 := by
    simp only [gaps,hnext,forwardSpan,hwrap,Rat.cast_one]
  rw [hlast] at hp
  linarith

theorem prefix_forwardSpan {n : ℕ} (hn : 0<n) (gap : Fin (n+1) → ℝ)
    (hsum : ∑ i,gap i=1) (i : Fin (n+1)) :
    forwardSpan (fun j => prefixAt gap j.val) i (SourcePathDomain.Cyclic.next i)=gap i := by
  by_cases hi : i.val+1<n+1
  · have hnext : (SourcePathDomain.Cyclic.next i).val=i.val+1 := by
      simp [SourcePathDomain.Cyclic.next,Nat.mod_eq_of_lt hi]
    have hw : wrap i (SourcePathDomain.Cyclic.next i) = 0 := by
      unfold wrap
      rw [hnext]
      have hnot : ¬ (i.val + 1 < i.val) := by omega
      simp only [hnot, ite_false]
    simp only [forwardSpan, hw, Rat.cast_zero, add_zero, hnext]
    rw [prefixAt_succ gap i.val i.isLt]
    have he : (⟨i.val, i.isLt⟩ : Fin (n+1)) = i := Fin.ext rfl
    rw [he]
    ring
  · have hiLast : i.val=n := by omega
    have hiEq : i=Fin.last n := Fin.ext hiLast
    subst i
    have hnext : SourcePathDomain.Cyclic.next (Fin.last n)=(0 : Fin (n+1)) := by
      apply Fin.ext
      simp [SourcePathDomain.Cyclic.next]
    have hp := prefixAt_succ gap n (by omega : n<n+1)
    have hl : (⟨n,by omega⟩ : Fin (n+1))=Fin.last n := rfl
    rw [prefixAt_full,hsum,hl] at hp
    simp only [forwardSpan,hnext,Fin.val_zero,Fin.val_last,prefixAt_zero,
      wrap,hn,ite_true,Rat.cast_one]
    linarith

def turn {n : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (original : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (fun j => gaps original (frame.gap j)) i

def coordinates {n : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (original : Fin (n+1) → ℝ) (i : Fin n) : ℝ := turn frame original i.succ

theorem turn_zero {n : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (original : Fin (n+1) → ℝ) : turn frame original 0=0 := by
  simp [turn,prefix_eq_prefixAt,prefixAt_zero]

theorem turns_coordinates {n : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (original : Fin (n+1) → ℝ) :
    DiskCovering.N27.Lower.Residual.SourcePhysical.turns (coordinates frame original)=turn frame original := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (turn_zero frame original).symm

/-- The same finite Data/check preserves the FULL closed turn domain. -/
theorem domain {n : ℕ} (hn : 0<n) (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (checked : frame.check=true) (original : Fin (n+1) → ℝ)
    (hdomain : SourcePathDomain.Cyclic.Domain original) : SourcePathDomain.Cyclic.Domain (turn frame original) := by
  have valid := Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound checked
  have hsum : (∑ i,gaps original (frame.gap i))=1 := by
    rw [frame.sum_gap valid]
    exact gaps_sum hn original
  intro i
  have hid : forwardSpan (turn frame original) i (SourcePathDomain.Cyclic.next i)=
      gaps original (frame.gap i) := by
    change forwardSpan (fun j => Energy.Graph.Exact.CyclicAngleTransport.anglePrefix
      (fun k => gaps original (frame.gap k)) j) i (SourcePathDomain.Cyclic.next i) = _
    simp_rw [prefix_eq_prefixAt]
    exact prefix_forwardSpan hn (fun j => gaps original (frame.gap j)) hsum i
  rw [hid]
  exact hdomain (frame.gap i)

theorem turn_identity {n : ℕ} (hn : 0<n)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (checked : frame.check=true)
    (original : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    turn frame original i=(frame.sign : ℝ)*(original (frame.anchor i)-original frame.base)+
      (frame.period i : ℝ) := by
  have h := frame.prefix_identity (Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound checked)
    (gaps original) i
  rw [gaps_sum hn original] at h
  simp_rw [prefix_eq_prefixAt,prefix_gaps] at h
  change prefixAt (fun j => gaps original (frame.gap j)) i.val=_ at h
  rw [turn,prefix_eq_prefixAt]
  rw [h]
  ring

def transformPoint {B : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data B)
    (base : ℝ) (p : Point) : Point :=
  Energy.Graph.Exact.CyclicAngleTransport.reflect frame.reverse (rotatePoint (-base) p)

theorem transform_sqDist {B : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data B)
    (base : ℝ) (p q : Point) :
    sqDist (transformPoint frame base p) (transformPoint frame base q)=sqDist p q := by
  simp only [transformPoint,Energy.Graph.Exact.CyclicAngleTransport.sqDist_reflect,
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.sqDist_rotate]

theorem unitPoint_circle (θ : ℝ) :
    unitPoint θ=Energy.Graph.Exact.CyclicAngleTransport.circle θ := by
  simp [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,Energy.Graph.Exact.CyclicAngleTransport.circle]

theorem unitPoint_turn (t : ℝ) : unitPoint (2*Real.pi*t)=boundaryPoint t := by
  simp [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,boundaryPoint]

theorem rotate_unitPoint (base t : ℝ) :
    rotatePoint (-base) (unitPoint (2*Real.pi*t))=unitPoint (2*Real.pi*(t-base)) := by
  rw [unitPoint_turn,unitPoint_turn,rotatePoint_boundaryPoint]
  congr 1

/-- Integer periods are removed only after the exact shared-turn identity;
every transformed anchor uses the same reflection and the same base phase. -/
theorem transform_anchor {n : ℕ} (hn : 0<n)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) (checked : frame.check=true)
    (original : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    transformPoint frame (original frame.base)
      (unitPoint (2*Real.pi*original (frame.anchor i)))=
      unitPoint (2*Real.pi*turn frame original i) := by
  rw [transformPoint,rotate_unitPoint,unitPoint_circle,unitPoint_circle]
  rw [Energy.Graph.Exact.CyclicAngleTransport.reflect_circle,turn_identity hn frame checked]
  have hid : 2*Real.pi*((frame.sign : ℝ)*(original (frame.anchor i)-original frame.base)+
      (frame.period i : ℝ))=(frame.sign : ℝ)*(2*Real.pi*(original (frame.anchor i)-original frame.base))+
        (frame.period i : ℝ)*(2*Real.pi) := by ring
  rw [hid]
  apply Prod.ext
  · exact (Real.cos_add_int_mul_two_pi _ _).symm
  · exact (Real.sin_add_int_mul_two_pi _ _).symm

def transformPlacement {B k : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data B)
    (base : ℝ) (p : Placement k) : Placement k where
  centerMap := p.centerMap
  anchors := fun i => transformPoint frame base (p.anchors i)
  faceWitness := fun i => transformPoint frame base (p.faceWitness i)

theorem position {B k : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data B)
    (base : ℝ) (p : Placement k) (centers : Fin k → Point) (v : Hub ⊕ ℕ) :
    (transformPlacement frame base p).position (fun i => transformPoint frame base (centers i)) v=
      transformPoint frame base (p.position centers v) := by
  rcases v with (i | f) | i <;> rfl

theorem premises {B k : ℕ} (frame : Energy.Graph.Exact.CyclicAngleTransport.Data B)
    (base : ℝ) (p : Placement k) (centers : Fin k → Point) (radius : ℝ)
    (data : DiskCovering.N27.Lower.Residual.Data)
    (h : p.Premises data centers radius) :
    (transformPlacement frame base p).Premises data
      (fun i => transformPoint frame base (centers i)) radius := by
  intro e he
  rw [position,position,transform_sqDist]
  exact h e he




end
end DiskCovering.N27.Lower.Residual.PhaseFrame
