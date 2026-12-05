module

public import DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry

meta import DiskCovering.Basic
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
meta import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Normalization
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.PreparedCover
meta import DiskCovering.Geometry.Basic.Projection
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
meta import DiskCovering.Geometry.Circle.CircleArcConvexity
meta import DiskCovering.Geometry.Circle.CircleCenterBranch
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleTriangleSine
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.Circle.ThreeNeighborDisks
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexEuler
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking
meta import DiskCovering.Geometry.Radial.BoundaryArcCapacity
meta import DiskCovering.Geometry.Radial.BoundaryDirectionCap
meta import DiskCovering.Geometry.Radial.RadialArcCapacity
meta import DiskCovering.Geometry.Radial.RadialBoundaryArc
meta import DiskCovering.Geometry.Radial.RadialBoundaryCycle
meta import DiskCovering.Geometry.Radial.RadialBoundaryPartition
meta import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
meta import DiskCovering.Geometry.Radial.RadialBoundaryVertices
meta import DiskCovering.Geometry.Radial.RadialCapCore
meta import DiskCovering.Geometry.Radial.RadialCycleNeighbors
meta import DiskCovering.Geometry.Radial.RadialFaceExtension
meta import DiskCovering.Geometry.Radial.RadialNormalization
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Cells
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Edges
meta import DiskCovering.Geometry.UnitDiskVoronoi.Euler
meta import DiskCovering.Geometry.UnitDiskVoronoi.Faces
meta import DiskCovering.Geometry.UnitDiskVoronoi.Graph
meta import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
meta import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.TouchingTwoDiskArc
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Geometry.Wheel.UnitArcView
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N20.Lower.Classification.ActualEntrance
meta import DiskCovering.N20.Lower.Classification.AngularGeometry
meta import DiskCovering.N20.Lower.Classification.CentralSix
meta import DiskCovering.N20.Lower.Classification.CoreData
meta import DiskCovering.N20.Lower.Classification.CoreEnumeration
meta import DiskCovering.N20.Lower.Classification.LiteralTransport
meta import DiskCovering.N20.Lower.Classification.NormalForms.Model
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensPropagation
meta import DiskCovering.N20.Lower.Classification.NormalForms.Parameters
meta import DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
meta import DiskCovering.N20.Lower.Classification.NormalForms.Windows
meta import DiskCovering.N20.Lower.Forest.ArcCaps
meta import DiskCovering.N20.Lower.Forest.Domain
meta import DiskCovering.N20.Lower.Forest.ForceBuilder
meta import DiskCovering.N20.Lower.Forest.ForceCertificate
meta import DiskCovering.N20.Lower.Forest.ForceSoundness
meta import DiskCovering.N20.Lower.Forest.Network
meta import DiskCovering.N20.Lower.Forest.RawData
meta import DiskCovering.N20.Lower.Forest.RawTreeAdapter
meta import DiskCovering.N20.Lower.Forest.Transport
meta import DiskCovering.N20.Lower.Forest.Tree
meta import DiskCovering.N20.Lower.Forest.WeightedForce

@[expose] public section

/-! Geometric necessity of the complete common-window run, including the
closing pair of active edges.  The invariant preserves the same real phase
and the actual last/first root faces; intermediate closures do not create
new centers or choose independent endpoint phases. -/

namespace DiskCovering.N20.Classification.NormalForms.WindowGeometry

open UnitDiskVoronoi Forest AngularGeometry CoreEnumeration

def Edge (B : ℕ) (K : CoreEnumeration.Complex) (a b : ℕ) : Prop :=
  ∃ f ∈ K, a%B ∈ f ∧ b%B ∈ f

def Connection (B : ℕ) (K : CoreEnumeration.Complex) (a owner : ℕ) : Prop :=
  ∃ f ∈ K, a%B ∈ f ∧ owner ∈ f

theorem capRun_subset_tail (B owner position : ℕ) (cap : Cap) (rest : Fan) :
    (capRun B owner (position+cap.removed+1) rest).1 ⊆
      (capRun B owner position (cap::rest)).1 := by
  intro f hf
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by
    simpa [Nat.add_assoc] using hf))

theorem capRun_root (B owner position : ℕ) (cap : Cap) (rest : Fan) :
    triangle (position%B) ((position+cap.removed+1)%B) owner ∈
      (capRun B owner position (cap::rest)).1 := by
  simp [capRun,Nat.add_assoc]

theorem capRun_end_connection (B owner position : ℕ) (fan : Fan) (K : CoreEnumeration.Complex)
    (hfaces : (capRun B owner position fan).1 ⊆ K)
    (hstart : Connection B K position owner) :
    Connection B K (position+weight fan) owner := by
  induction fan generalizing position with
  | nil => simpa [weight] using hstart
  | cons cap rest ih =>
    have hroot := hfaces (capRun_root B owner position cap rest)
    have htail : (capRun B owner (position+cap.removed+1) rest).1 ⊆ K :=
      (capRun_subset_tail B owner position cap rest).trans hfaces
    have hconn : Connection B K (position+cap.removed+1) owner := by
      refine ⟨_,hroot,?_,?_⟩ <;> simp [triangle]
    have h := ih (position+cap.removed+1) htail hconn
    simpa [weight,Nat.add_assoc] using h

theorem edge_four {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hr : 0 ≤ r)
    (a b : ℕ) (he : Edge (n+1) (model (n+1) k p) a b) :
    length (vsub (boundaryPoint (lift u ((a : ℤ)-1)))
      (boundaryPoint (lift u b))) ≤ 4*r := by
  obtain ⟨f,hf,ha,hb⟩ := he
  exact four_rods x hr a b hf
    (by rwa [nat_residue hn]) (by rwa [nat_residue hn])

theorem edges_six {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hr : 0 ≤ r)
    (a middle b : ℕ)
    (he : Edge (n+1) (model (n+1) k p) a middle)
    (hf : Edge (n+1) (model (n+1) k p) middle b) :
    length (vsub (boundaryPoint (lift u ((a : ℤ)-1)))
      (boundaryPoint (lift u b))) ≤ 6*r := by
  obtain ⟨f,hfface,ha,hmf⟩ := he
  obtain ⟨g,hgface,hmg,hb⟩ := hf
  exact six_rods x hr a b (middle%(n+1)) hfface hgface
    (by rwa [nat_residue hn]) hmf hmg
    (by rwa [nat_residue hn])

theorem connections_six {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hr : 0 ≤ r)
    (a owner b : ℕ)
    (he : Connection (n+1) (model (n+1) k p) a owner)
    (hf : Connection (n+1) (model (n+1) k p) b owner) :
    length (vsub (boundaryPoint (lift u ((a : ℤ)-1)))
      (boundaryPoint (lift u b))) ≤ 6*r := by
  obtain ⟨f,hfface,ha,hmf⟩ := he
  obtain ⟨g,hgface,hb,hmg⟩ := hf
  exact six_rods x hr a b owner hfface hgface
    (by rwa [nat_residue hn]) hmf hmg
    (by rwa [nat_residue hn])

theorem cap_window {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (a span : ℕ)
    (hspan : span ≤ (n+1)-11)
    (he : Edge (n+1) (model (n+1) k p) a (a+span)) :
    lift u ((a : ℤ)+(span : ℤ))-lift u ((a : ℤ)-1) ≤
      (Windows.C4 : ℝ)/(Windows.D : ℝ) := by
  have hd := edge_four x hn hr a (a+span) he
  have hs := window_short u hn hu a span 1 r (by decide) hr hrU
    (four_budget hn hspan) (by simpa using hd)
  simpa [cap,capQ,capNumerator,denominator,Windows.C4,Windows.D] using hs

theorem adjacent_window {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (a first second : ℕ)
    (hfirst : first ≤ (n+1)-11) (hsecond : second ≤ (n+1)-11)
    (he : Edge (n+1) (model (n+1) k p) a (a+first))
    (hf : Edge (n+1) (model (n+1) k p) (a+first) (a+first+second)) :
    lift u ((a : ℤ)+(first+second : ℕ))-lift u ((a : ℤ)-1) ≤
      (Windows.C6 : ℝ)/(Windows.D : ℝ) := by
  have hd := edges_six x hn hr a (a+first) (a+first+second) he hf
  have hs := window_short u hn hu a (first+second) 2 r (by decide) hr hrU
    (adjacent_budget hn (by omega)) (by simpa [Nat.add_assoc] using hd)
  simpa [cap,capQ,capNumerator,denominator,Windows.C6,Windows.D] using hs

theorem fan_window {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (a owner : ℕ) (fan : Fan)
    (hweight : weight fan ≤ (n+1)-9)
    (hfaces : (capRun (n+1) owner a fan).1 ⊆ model (n+1) k p)
    (hstart : Connection (n+1) (model (n+1) k p) a owner) :
    lift u ((a : ℤ)+(weight fan : ℤ))-lift u ((a : ℤ)-1) ≤
      (Windows.C6 : ℝ)/(Windows.D : ℝ) := by
  have hend := capRun_end_connection (n+1) owner a fan _ hfaces hstart
  have hd := connections_six x hn hr a owner (a+weight fan) hstart hend
  have hs := window_short u hn hu a (weight fan) 2 r (by decide) hr hrU
    (fan_budget hn hweight) (by simpa using hd)
  simpa [cap,capQ,capNumerator,denominator,Windows.C6,Windows.D] using hs

structure StateValid {n k : ℕ} (p : Parameter) (u : Fin n → ℝ)
    (s : Windows.State) : Prop where
  shape : s.matrix.size = n+1
  difference : OriginLens.Realizes (n+1) s.matrix (phase u)
  previous_le : s.previous ≤ s.position
  previous_zero : s.previous = 0 ↔ s.position = 0
  first_zero : s.first = 0 ↔ s.position = 0
  previous_bound : s.previous ≤ (n+1)-11
  first_bound : s.first ≤ (n+1)-11
  previous_edge : 0 < s.previous →
    Edge (n+1) (model (n+1) k p) (s.position-s.previous) s.position
  first_edge : 0 < s.first → Edge (n+1) (model (n+1) k p) 0 s.first

theorem StateValid.withMatrix {n k : ℕ} {p : Parameter} {u : Fin n → ℝ}
    {s : Windows.State} (h : StateValid (k := k) p u s)
    (M : RawMatrix) (hM : OriginLens.Realizes (n+1) M (phase u)) (hs : M.size = n+1) :
    StateValid (k := k) p u ⟨M,s.position,s.previous,s.first⟩ :=
  ⟨hs,hM,h.previous_le,h.previous_zero,h.first_zero,h.previous_bound,h.first_bound,
    h.previous_edge,h.first_edge⟩

theorem capStep_sound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (s : Windows.State)
    (hs : StateValid (k := k) p u s) (c : Cap) (hc : c.removed ≤ (n+1)-12)
    (he : Edge (n+1) (model (n+1) k p) s.position (s.position+c.removed+1)) :
    ∃ out, Windows.capStep (n+1) s c = some out ∧
      StateValid (k := k) p u out ∧ out.position = s.position+c.removed+1 := by
  let advance := c.removed+1
  have ha : 0 < advance := by dsimp [advance]; omega
  have hab : advance ≤ (n+1)-11 := by dsimp [advance]; omega
  have he' : Edge (n+1) (model (n+1) k p) s.position (s.position+advance) := by
    simpa [advance,Nat.add_assoc] using he
  obtain ⟨M₁,hcall₁,hvalid₁,hshape₁⟩ : ∃ M,
      (if 0 < c.removed then Windows.add (n+1) s.matrix s.position advance Windows.C4
        else some s.matrix) = some M ∧
      OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
    by_cases hh : 0 < c.removed
    · obtain ⟨M,hM,hv,hshape⟩ := add_sound u hn s.matrix hs.shape hs.difference
        s.position advance Windows.C4 (by omega) (by norm_num [Windows.C4])
        (cap_window x hn hu hr hrU s.position advance hab he')
      exact ⟨M,by simpa [hh] using hM,hv,hshape⟩
    · exact ⟨s.matrix,by simp [hh],hs.difference,hs.shape⟩
  obtain ⟨M₂,hcall₂,hvalid₂,hshape₂⟩ : ∃ M,
      (if 0 < s.previous then Windows.add (n+1) M₁
        ((s.position : ℤ)-(s.previous : ℤ)) (s.previous+advance) Windows.C6
        else some M₁) = some M ∧
      OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
    by_cases hp : 0 < s.previous
    · have hpos : s.position-s.previous+s.previous = s.position :=
        Nat.sub_add_cancel hs.previous_le
      have hpreviousBound := hs.previous_bound
      have hadj := adjacent_window x hn hu hr hrU (s.position-s.previous)
        s.previous advance hs.previous_bound hab (by simpa [hpos] using hs.previous_edge hp)
        (by simpa [hpos] using he')
      have hcast : ((s.position-s.previous : ℕ) : ℤ) =
          (s.position : ℤ)-(s.previous : ℤ) := by omega
      rw [hcast] at hadj
      obtain ⟨M,hM,hv,hshape⟩ := add_sound u hn M₁ hshape₁ hvalid₁
        ((s.position : ℤ)-(s.previous : ℤ)) (s.previous+advance) Windows.C6
        (by omega) (by norm_num [Windows.C6]) hadj
      exact ⟨M,by simpa [hp] using hM,hv,hshape⟩
    · exact ⟨M₁,by simp [hp],hvalid₁,hshape₁⟩
  let out : Windows.State :=
    ⟨M₂,s.position+advance,advance,if s.first = 0 then advance else s.first⟩
  have hfirstpos : 0 < out.first := by
    dsimp [out]
    split_ifs <;> omega
  refine ⟨out,?_,?_,by simp [out,advance,Nat.add_assoc]⟩
  · simp [Windows.capStep,advance,hcall₁,hcall₂,out] 
  · refine ⟨hshape₂,hvalid₂,by dsimp [out]; omega,?_,?_,hab,?_,?_,?_⟩
    · dsimp [out]
      constructor <;> intro hh <;> omega
    · constructor
      · intro hh
        exact False.elim (by omega)
      · intro hh
        dsimp [out] at hh
        omega
    · dsimp [out]
      split_ifs
      · exact hab
      · exact hs.first_bound
    · intro _
      simpa [out,Nat.add_sub_cancel_right] using he'
    · intro _
      by_cases hzero : s.first = 0
      · have hposition : s.position = 0 := hs.first_zero.mp hzero
        simpa [out,hzero,hposition] using he'
      · simpa [out,hzero] using hs.first_edge (by omega)

theorem processCaps_sound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (s : Windows.State)
    (hs : StateValid (k := k) p u s) (owner : ℕ) (fan : Fan)
    (hc : FanPresented ((n+1)-12) fan)
    (hfaces : (capRun (n+1) owner s.position fan).1 ⊆ model (n+1) k p) :
    ∃ out, Windows.processCaps (n+1) s fan = some out ∧
      StateValid (k := k) p u out ∧ out.position = s.position+weight fan := by
  induction hc generalizing s with
  | nil => exact ⟨s,rfl,hs,by simp [weight]⟩
  | @cons cap rest hcap hrest ih =>
    have hroot := hfaces (capRun_root (n+1) owner s.position cap rest)
    have hedge : Edge (n+1) (model (n+1) k p) s.position
        (s.position+cap.removed+1) := by
      refine ⟨_,hroot,?_,?_⟩ <;> simp [triangle]
    obtain ⟨next,hnext,hvalid,hpos⟩ := capStep_sound x hn hu hr hrU s hs cap hcap.1 hedge
    have htail : (capRun (n+1) owner next.position rest).1 ⊆ model (n+1) k p := by
      rw [hpos]
      exact (capRun_subset_tail (n+1) owner s.position cap rest).trans hfaces
    obtain ⟨out,hout,hvalid',hpos'⟩ := ih next hvalid htail
    refine ⟨out,by simpa [Windows.processCaps,hnext] using hout,hvalid',?_⟩
    simp only [hpos,hpos',weight]
    omega

theorem child_sound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (s : Windows.State)
    (hs : StateValid (k := k) p u s) (owner : ℕ) (fan : Fan)
    (hc : FanPresented ((n+1)-12) fan) (hw : weight fan ≤ (n+1)-9)
    (hfaces : (capRun (n+1) owner s.position fan).1 ⊆ model (n+1) k p)
    (hstart : Connection (n+1) (model (n+1) k p) s.position owner) :
    ∃ out, Windows.child (n+1) s fan = some out ∧
      StateValid (k := k) p u out ∧ out.position = s.position+weight fan := by
  obtain ⟨M,hM,hvalid,hshape⟩ := add_sound u hn s.matrix hs.shape hs.difference
    s.position (weight fan) Windows.C6 (by omega) (by norm_num [Windows.C6])
    (fan_window x hn hu hr hrU s.position owner fan hw hfaces hstart)
  let start : Windows.State := ⟨M,s.position,s.previous,s.first⟩
  obtain ⟨out,hout,houtvalid,hpos⟩ := processCaps_sound x hn hu hr hrU start
    (hs.withMatrix M hvalid hshape) owner fan hc hfaces
  exact ⟨out,by simpa [Windows.child,hM,start] using hout,houtvalid,hpos⟩

theorem close_sound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (s : Windows.State)
    (hs : StateValid (k := k) p u s) (hpos : s.position = n+1) :
    ∃ M, Windows.close (n+1) s = some M ∧
      OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
  have hprev : 0 < s.previous := by
    have h := hs.previous_zero
    omega
  have hfirst : 0 < s.first := by
    have h := hs.first_zero
    omega
  have hsum : (n+1)-s.previous+s.previous = n+1 := by
    have hle := hs.previous_le
    omega
  have helast : Edge (n+1) (model (n+1) k p) ((n+1)-s.previous) (n+1) := by
    simpa [hpos] using hs.previous_edge hprev
  have hefirst : Edge (n+1) (model (n+1) k p) (n+1) ((n+1)+s.first) := by
    obtain ⟨f,hf,hzero,hend⟩ := hs.first_edge hfirst
    refine ⟨f,hf,?_,?_⟩
    · simpa using hzero
    · simpa [Nat.add_mod] using hend
  have hadj := adjacent_window x hn hu hr hrU ((n+1)-s.previous)
    s.previous s.first hs.previous_bound hs.first_bound
    (by simpa [hsum] using helast) (by simpa [hsum] using hefirst)
  have hcast : (((n+1)-s.previous : ℕ) : ℤ) =
      ((n+1 : ℕ) : ℤ)-(s.previous : ℤ) := by
    have hle := hs.previous_le
    omega
  rw [hcast] at hadj
  obtain ⟨M,hM,hvalid,hshape⟩ := add_sound u hn s.matrix hs.shape hs.difference
    (((n+1 : ℕ) : ℤ)-(s.previous : ℤ)) (s.previous+s.first) Windows.C6
    (by have hp := hs.previous_bound; have hf := hs.first_bound; omega)
    (by norm_num [Windows.C6]) hadj
  exact ⟨M,by simpa [Windows.close,hpos,hprev,hfirst] using hM,hvalid,hshape⟩

theorem finishRows_sound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (s : Windows.State)
    (hs : StateValid (k := k) p u s) (index : ℕ) (fans : FanRow)
    (hfaces : (annulusRun (n+1) k index s.position fans).1 ⊆ model (n+1) k p)
    (hfull : s.position+rowWeight fans = n+1)
    (hfan : ∀ fan ∈ fans,
      FanPresented ((n+1)-12) fan ∧ weight fan ≤ (n+1)-9) :
    ∃ M, Windows.finishRows (n+1) s fans = some M ∧
      OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
  induction fans generalizing s index with
  | nil =>
    have hp : s.position = n+1 := by simpa [rowWeight] using hfull
    simpa [Windows.finishRows] using close_sound x hn hu hr hrU s hs hp
  | cons fan rest ih =>
    have hguard : triangle (s.position%(n+1))
        ((n+1)+(index+k-1)%k) ((n+1)+index) ∈ model (n+1) k p := by
      exact hfaces (by simp [annulusRun])
    have hstart : Connection (n+1) (model (n+1) k p) s.position ((n+1)+index) := by
      refine ⟨_,hguard,?_,?_⟩ <;> simp [triangle]
    have hcap : (capRun (n+1) ((n+1)+index) s.position fan).1 ⊆ model (n+1) k p := by
      intro f hf
      apply hfaces
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hf)
    have hrest : (annulusRun (n+1) k (index+1)
        (s.position+weight fan) rest).1 ⊆ model (n+1) k p := by
      intro f hf
      apply hfaces
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      simpa [capRun_position] using hf
    obtain ⟨next,hnext,hvalid,hpos⟩ := child_sound x hn hu hr hrU s hs
      ((n+1)+index) fan (hfan fan (by simp)).1 (hfan fan (by simp)).2 hcap hstart
    have hfull' : next.position+rowWeight rest = n+1 := by
      rw [hpos]
      simpa [rowWeight,Nat.add_assoc] using hfull
    have hfaces' : (annulusRun (n+1) k (index+1) next.position rest).1 ⊆
        model (n+1) k p := by simpa [hpos] using hrest
    obtain ⟨M,hM,hvalid',hshape⟩ := ih next hvalid (index+1) hfaces' hfull'
      (fun f hf => hfan f (by simp [hf]))
    exact ⟨M,by simpa [Windows.finishRows,hnext] using hM,hvalid',hshape⟩

/-- Every realized cap/fan model with the advertised finite size bounds
survives the complete prefix-pruned common-window computation. -/
theorem run_sound {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hfull : rowWeight p.fans = n+1)
    (hfan : ∀ fan ∈ p.fans,
      FanPresented ((n+1)-12) fan ∧ weight fan ≤ (n+1)-9) :
    ∃ M, Windows.run (n+1) p.fans = some M ∧
      OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
  obtain ⟨base,hbase,hvalid,hshape⟩ := base_sound u hn hu
  let start : Windows.State := ⟨base,0,0,0⟩
  have hstart : StateValid (k := k) p u start := by
    refine ⟨hshape,hvalid,by simp [start],by simp [start],by simp [start],
      by simp [start],by simp [start],?_,?_⟩ <;> intro h <;> simp [start] at h
  have hfaces : (annulusRun (n+1) k 0 start.position p.fans).1 ⊆
      model (n+1) k p := by
    intro f hf
    exact Finset.mem_union_right _ hf
  obtain ⟨M,hM,hMvalid,hMshape⟩ := finishRows_sound x hn hu hr hrU start hstart
    0 p.fans hfaces (by simpa [start] using hfull) hfan
  exact ⟨M,by simpa [Windows.run,hbase,start] using hM,hMvalid,hMshape⟩

theorem branch_boundaries (branch : Fin 5) :
    12 ≤ (CoreData.actual branch).boundary ∧ (CoreData.actual branch).boundary ≤ 14 := by
  revert branch; native_decide

/-- Consumer for the independent presentation enumeration.  The conclusion
contains the actual run, not an alternative equivalent window checker. -/
theorem presentation_windows {branch : Fin 5} {p : Parameter}
    (hp : Presentation branch p)
    {n : ℕ} (hB : (CoreData.actual branch).boundary = n+1)
    {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n (CoreData.actual branch).circle p u r)
    (hu : OrderedAngles u) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) :
    ∃ M, Windows.run (CoreData.actual branch).boundary p.fans = some M ∧
      OriginLens.Realizes (CoreData.actual branch).boundary M (phase u) ∧
      M.size = (CoreData.actual branch).boundary := by
  have hb := branch_boundaries branch
  have hn : 11 ≤ n ∧ n ≤ 13 := by omega
  have hfull : rowWeight p.fans = n+1 := hp.fullCycle.trans hB
  have hfan : ∀ fan ∈ p.fans,
      FanPresented ((n+1)-12) fan ∧ weight fan ≤ (n+1)-9 := by
    intro fan hf
    have h := hp.fans fan hf
    simpa [hB] using And.intro h.1 h.2.1
  simpa [hB] using run_sound x hn hu hr hrU hfull hfan

end DiskCovering.N20.Classification.NormalForms.WindowGeometry
