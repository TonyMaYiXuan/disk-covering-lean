module

public import DiskCovering.N22.Lower.Certificates.NetworkReader
public import DiskCovering.N22.Lower.Certificates.AngleCells
public import DiskCovering.N22.Lower.Certificates.NetworkData.Block000
meta import DiskCovering.N22.Lower.Certificates.NetworkReader
meta import DiskCovering.N22.Lower.Certificates.AngleCells
meta import DiskCovering.N22.Lower.Certificates.NetworkData.Block000

@[expose] public section
namespace DiskCovering.N22.Lower.Certificates.D3Defect0

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3Defect0 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 8 64 112 91 14 14 22 28 28)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 64 112 91 14 14 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 64 112 22 28 14 28 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨36 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 84 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 84, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3Defect0

namespace DiskCovering.N22.Lower.Certificates.D3Defect1

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3Defect1 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 9 64 112 91 14 14 22 28 28)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 64 112 91 14 14 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 64 112 22 28 14 28 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨36 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 84 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 84, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3Defect1

namespace DiskCovering.N22.Lower.Certificates.D3Defect2

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3Defect2 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 10 64 112 91 14 14 22 28 28)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 64 112 91 14 14 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 64 112 22 28 14 28 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨36 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 84 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 84, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3Defect2

namespace DiskCovering.N22.Lower.Certificates.D3Defect3

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3Defect3 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 11 64 112 91 14 14 22 28 28)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 64 112 91 14 14 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 64 112 22 28 14 28 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨36 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 84 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 84, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3Defect3

namespace DiskCovering.N22.Lower.Certificates.D3Defect4

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 14 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3Defect4 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 12 64 112 91 14 14 22 28 28)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 64 112 91 14 14 14 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 64 112 22 28 14 28 where
  center := fun i => ⟨14 + i.val, by omega⟩
  witness := fun i => ⟨36 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 84 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 84, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3Defect4
