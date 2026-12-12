module

public import DiskCovering.N22.Lower.Certificates.NetworkReader
public import DiskCovering.N22.Lower.Certificates.AngleCells
public import DiskCovering.N22.Lower.Certificates.NetworkData.Block001
meta import DiskCovering.N22.Lower.Certificates.NetworkReader
meta import DiskCovering.N22.Lower.Certificates.AngleCells
meta import DiskCovering.N22.Lower.Certificates.NetworkData.Block001

@[expose] public section
namespace DiskCovering.N22.Lower.Certificates.D1Distinct0

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct0 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 13 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct0

namespace DiskCovering.N22.Lower.Certificates.D1Distinct1

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct1 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 14 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct1

namespace DiskCovering.N22.Lower.Certificates.D1Distinct2

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct2 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 15 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct2

namespace DiskCovering.N22.Lower.Certificates.D1Distinct3

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct3 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 16 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct3

namespace DiskCovering.N22.Lower.Certificates.D1Distinct4

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct4 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 17 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct4

namespace DiskCovering.N22.Lower.Certificates.D1Distinct5

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct5 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 18 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct5

namespace DiskCovering.N22.Lower.Certificates.D1Distinct6

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct6 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 19 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct6

namespace DiskCovering.N22.Lower.Certificates.D1Distinct7

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct7 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 20 41 49 91 14 16 16 11 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 49 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 49 16 11 14 16 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨30 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 33 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 33, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct7

namespace DiskCovering.N22.Lower.Certificates.D1Distinct8

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 13 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Distinct8 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 21 41 52 78 13 15 16 12 16)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 41 52 78 13 15 13 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 41 52 16 12 13 16 where
  center := fun i => ⟨13 + i.val, by omega⟩
  witness := fun i => ⟨29 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 36 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 36, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Distinct8
