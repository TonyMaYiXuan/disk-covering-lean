module

public import DiskCovering.N22.Lower.Certificates.NetworkReader
public import DiskCovering.N22.Lower.Certificates.AngleCells
public import DiskCovering.N22.Lower.Certificates.NetworkData.Block000
meta import DiskCovering.N22.Lower.Certificates.NetworkReader
meta import DiskCovering.N22.Lower.Certificates.NetworkData.Block000
meta import DiskCovering.Basic
meta import DiskCovering.Energy.Analytic.QuadraticSimplex
meta import DiskCovering.Energy.Analytic.TrigonometricQuadratic
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Energy.Graph.GramDomination
meta import DiskCovering.Energy.Graph.GraphEnergy
meta import DiskCovering.Energy.Graph.GraphSchurElimination
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.N22.Lower.Certificates.AngleCells
meta import DiskCovering.N22.Lower.Certificates.AngleTransport
meta import DiskCovering.N22.Lower.Certificates.EnergyInterface
meta import DiskCovering.N22.Lower.Certificates.FaceRodTransport
meta import DiskCovering.N22.Lower.Energy.CosineIntegralRemainder
meta import DiskCovering.N22.Lower.Exact.CosineSimplexCertificate
meta import DiskCovering.N22.Lower.Exact.PolyhedralGramCertificate
meta import DiskCovering.N22.Lower.Exact.RationalSchurCertificate
meta import DiskCovering.N22.Root.Radius

@[expose] public section

namespace DiskCovering.N22.Certificates.D3TwoFans3Cell2

def boxData : AngleCells.Cell 16 := [⟨4, 0, 1⟩, ⟨11, 0, 1⟩, ⟨15, 0, 1⟩]

def decoded := CompactData.parse NetworkData.D3TwoFans3Cell2 (NetworkReader.record 5 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Certificates.D3TwoFans3Cell2
