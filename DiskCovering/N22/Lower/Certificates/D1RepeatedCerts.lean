module

public import DiskCovering.N22.Lower.Certificates.NetworkReader
public import DiskCovering.N22.Lower.Certificates.AngleCells
public import DiskCovering.N22.Lower.Certificates.NetworkData.Block001
meta import DiskCovering.N22.Lower.Certificates.NetworkReader
meta import DiskCovering.N22.Lower.Certificates.AngleCells
meta import DiskCovering.N22.Lower.Certificates.NetworkData.Block001

@[expose] public section
namespace DiskCovering.N22.Lower.Certificates.D1Repeated0

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Repeated0 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 22 38 41 91 14 16 15 9 14)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 38 41 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 38 41 15 9 14 14 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨29 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 27 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 27, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Repeated0

namespace DiskCovering.N22.Lower.Certificates.D1Repeated1

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Repeated1 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 23 38 41 91 14 16 15 9 14)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 38 41 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 38 41 15 9 14 14 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨29 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 27 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 27, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Repeated1

namespace DiskCovering.N22.Lower.Certificates.D1Repeated2

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Repeated2 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 24 38 41 91 14 16 15 9 14)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 38 41 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 38 41 15 9 14 14 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨29 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 27 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 27, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Repeated2

namespace DiskCovering.N22.Lower.Certificates.D1Repeated3

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Repeated3 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 25 38 41 91 14 16 15 9 14)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 38 41 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 38 41 15 9 14 14 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨29 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 27 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 27, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Repeated3

namespace DiskCovering.N22.Lower.Certificates.D1Repeated4

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D1Repeated4 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 26 38 41 91 14 16 15 9 14)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 38 41 91 14 16 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 38 41 15 9 14 14 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨29 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 27 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 27, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D1Repeated4
