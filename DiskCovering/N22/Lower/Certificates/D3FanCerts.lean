module

public import DiskCovering.N22.Lower.Certificates.NetworkReader
public import DiskCovering.N22.Lower.Certificates.AngleCells
public import DiskCovering.N22.Lower.Certificates.NetworkData.Block000
meta import DiskCovering.N22.Lower.Certificates.NetworkReader
meta import DiskCovering.N22.Lower.Certificates.AngleCells
meta import DiskCovering.N22.Lower.Certificates.NetworkData.Block000

@[expose] public section
namespace DiskCovering.N22.Lower.Certificates.D3EarFan

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 15 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3EarFan (DiskCovering.N22.Lower.Certificates.NetworkReader.record 7 52 77 105 15 31 18 19 20)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 52 77 105 15 31 15 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 52 77 18 19 15 20 where
  center := fun i => ⟨15 + i.val, by omega⟩
  witness := fun i => ⟨33 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 57 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 57, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3EarFan

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans1Cell0

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := []

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans1Cell0 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 0 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans1Cell0

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell0

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := [⟨15, 0, 1⟩]

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans2Cell0 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 1 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell0

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell1

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := [⟨15, 1, 2⟩]

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans2Cell1 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 2 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell1

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := [⟨15, 1, 2⟩]

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans3Cell0 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 3 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell1

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := [⟨11, 1, 2⟩, ⟨15, 0, 1⟩]

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans3Cell1 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 4 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell1

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell2

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := [⟨4, 0, 1⟩, ⟨11, 0, 1⟩, ⟨15, 0, 1⟩]

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans3Cell2 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 5 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell2

namespace DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell3

def boxData : DiskCovering.N22.Lower.Certificates.AngleCells.Cell 16 := [⟨4, 1, 2⟩, ⟨11, 0, 1⟩, ⟨15, 0, 1⟩]

def decoded := Exact.Certificate.CompactStream.parse DiskCovering.N22.Lower.Certificates.NetworkData.D3TwoFans3Cell3 (DiskCovering.N22.Lower.Certificates.NetworkReader.record 6 55 82 120 16 33 19 20 22)

theorem valid : decoded.isSome = true := by native_decide

def data := decoded.get valid

attribute [irreducible] data

def actual : DiskCovering.N22.Lower.Certificates.EnergyInterface.Certificate 55 82 120 16 33 16 := { data.energy with cap := 63312864959 / 250000000000 }

def faceTransport : DiskCovering.N22.Lower.Certificates.FaceRodTransport.Certificate 55 82 19 20 16 22 where
  center := fun i => ⟨16 + i.val, by omega⟩
  witness := fun i => ⟨35 + i.val, by omega⟩
  pin := fun i => ⟨i.val, by omega⟩
  face := data.face
  boundary := data.boundary
  kind := fun e => if h : e.val < 60 then
    Sum.inl (⟨e.val / 3, by omega⟩, ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩)
    else Sum.inr ⟨e.val - 60, by omega⟩

def transport : DiskCovering.N22.Lower.Certificates.AngleTransport.Certificate actual where
  pinCoefficient := data.transport.pinCoefficient
  reflected := data.transport.reflected
  lowerMultiplier := data.transport.lowerMultiplier
  upperMultiplier := data.transport.upperMultiplier

theorem actual_check : DiskCovering.N22.Lower.Certificates.EnergyInterface.check actual = true := by native_decide
theorem face_transport_check : DiskCovering.N22.Lower.Certificates.FaceRodTransport.check actual.rod faceTransport = true := by native_decide
theorem transport_check : DiskCovering.N22.Lower.Certificates.AngleTransport.check actual transport = true := by native_decide

end DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell3
