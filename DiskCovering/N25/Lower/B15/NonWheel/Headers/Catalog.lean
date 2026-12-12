module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block005
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block000
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block001
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block002
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block003
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block004
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Block005

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Headers.OldHeaders
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel
def trusted (xs : List (Header oldCount)) (ok : xs.all (PriceModel.Header.checked old)=true) : List Price :=
  xs.attach.map (fun h=>h.val.price old (List.all_eq_true.mp ok h.val h.property))

-- Take cardinalities before constructing any of the priced entries.
private theorem trusted_length (xs : List (Header oldCount)) (ok : xs.all (PriceModel.Header.checked old)=true) :
    (trusted xs ok).length = xs.length := by
  simp [trusted]

def entries : Array Price := ([trusted Block000.rows Block000.actual_check, trusted Block001.rows Block001.actual_check, trusted Block002.rows Block002.actual_check, trusted Block003.rows Block003.actual_check, trusted Block004.rows Block004.actual_check, trusted Block005.rows Block005.actual_check] : List (List Price)).flatten.toArray
theorem size_eq : entries.size=335 := by
  simp only [entries, List.size_toArray, List.length_flatten, List.map_cons, List.map_nil,
    trusted_length, List.sum_cons, List.sum_nil]
  native_decide

def bank (i : Fin 335) : Price := entries[i.val]'(size_eq.symm ▸ i.isLt)

private theorem trusted_stars (xs : List (Header oldCount)) (ok : xs.all (PriceModel.Header.checked old)=true) :
    (trusted xs ok).map PriceModel.Price.stars = xs.map PriceModel.Header.stars := by
  simp only [trusted, List.map_map]
  change xs.attach.map (fun h => PriceModel.Header.stars h.val) = _
  exact List.attach_map_val

/-- The map check only needs the stars, which are already stored in the headers. -/
@[no_expose] def stars : Array (Array K8.Annulus.EightAnnulus.Star) :=
  ([Block000.rows, Block001.rows, Block002.rows, Block003.rows, Block004.rows,
    Block005.rows].flatten.map PriceModel.Header.stars).toArray

private theorem stars_eq : entries.map PriceModel.Price.stars = stars := by
  simp [entries, stars, trusted_stars]

private theorem bank_stars (i : Fin 335) : stars[i.val]?.getD #[] = (bank i).stars := by
  rw [← stars_eq]
  have hi : i.val < entries.size := size_eq.symm ▸ i.isLt
  simp [hi, bank]

@[no_expose] def checkTickets (xs : List (Ticket 335)) : Bool :=
  xs.all fun p => p.checkedStars (stars[p.head.val]?.getD #[])

theorem checkTickets_eq (xs : List (Ticket 335)) :
    checkTickets xs = xs.all (PriceModel.Ticket.checked bank) := by
  simp only [checkTickets, bank_stars]; rfl

end DiskCovering.N25.Lower.B15.NonWheel.Headers.OldHeaders
