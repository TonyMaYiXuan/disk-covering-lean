module

public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.CatalogChunk00
public import DiskCovering.N30.Lower.Classification.TwoFan.Radial.CatalogChunk01
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.CatalogChunk00
meta import DiskCovering.N30.Lower.Classification.TwoFan.Radial.CatalogChunk01

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid)
open DiskCovering.N30.Lower.Classification.TwoFan.Prices (zeroFace)
def charts (i : Fin 20) : Chart :=
  if h : i.val < 10 then chartsChunk0 ⟨i.val, h⟩ else chartsChunk1 ⟨i.val - 10, by omega⟩

theorem angular_all (i : Fin 20) : AngularValid (charts i) := by
  by_cases h : i.val < 10
  · simpa [charts, h] using angular_chunk0 ⟨i.val, h⟩
  · simpa [charts, h] using angular_chunk1 ⟨i.val - 10, by omega⟩

theorem price_all (i : Fin 20) : PriceValid (charts i) := by
  by_cases h : i.val < 10
  · simpa [charts, h] using price_chunk0 ⟨i.val, h⟩
  · simpa [charts, h] using price_chunk1 ⟨i.val - 10, by omega⟩

def index (n : Fin 2) (r : Fin 10) : Fin 20 := ⟨10*n.val+r.val,by omega⟩
theorem role_eq : ∀ n r, (charts (index n r)).role = r := by native_decide
theorem face_eq : ∀ n r f k, (charts (index n r)).graph.faces f k =
    zeroFace 0 (n.val+3) f k := by native_decide
end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices
