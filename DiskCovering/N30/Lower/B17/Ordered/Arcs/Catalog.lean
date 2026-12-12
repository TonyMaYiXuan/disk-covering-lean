module

public import DiskCovering.N30.Lower.B17.Ordered.Arcs.Block000
public import DiskCovering.N30.Lower.B17.Ordered.Arcs.Block001

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered.Arcs
def blocks : List Checked := [DiskCovering.N30.Lower.B17.Ordered.Arcs.Block000.block, Block001.block]
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks
theorem table_size : table.val.size=68 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,DiskCovering.N30.Lower.B17.Ordered.Arcs.Block000.size_eq, Block001.size_eq]; decide
def entry (i : Fin 68) : Row := table.val.get (i.cast table_size.symm)
def ids : List Nat := [DiskCovering.N30.Lower.B17.Ordered.Arcs.Block000.ids, Block001.ids].flatten
theorem entry_id (i : Fin 68) : (entry i).id=i.val := by
  have h:=Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.id (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.id=ids := by
    simp only [blocks,ids,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,DiskCovering.N30.Lower.B17.Ordered.Arcs.Block000.id_map, Block001.id_map]
  have hm : ids=List.range 68 := by decide +kernel
  change ((blocks.map Subtype.val).flatten.map DiskCovering.N30.Lower.B17.Ordered.Arcs.Row.id)[i.val]? = some ((entry i).id) at h
  rw [he,hm,List.getElem?_range i.isLt] at h
  exact (Option.some.inj h).symm
theorem entry_checked (i : Fin 68) : checkRow (entry i)=true := table.property (i.cast table_size.symm)
def pathTree : Tree := (.branch 111 399678 (.branch 134 481883 (.branch 118 423327 (.branch 128 440852 (.leaf 0) (.leaf 1)) (.branch 111 368421 (.leaf 2) (.leaf 3))) (.branch 108 405551 (.branch 118 442387 (.leaf 4) (.branch 111 357095 (.leaf 5) (.leaf 6))) (.branch 118 436618 (.leaf 7) (.leaf 8)))) (.branch 118 388457 (.branch 128 487291 (.branch 111 427618 (.leaf 9) (.leaf 10)) (.branch 104 399383 (.leaf 11) (.branch 111 441805 (.leaf 12) (.leaf 13)))) (.branch 135 463556 (.branch 128 472391 (.branch 134 448698 (.leaf 14) (.leaf 15)) (.branch 134 445497 (.leaf 16) (.branch 104 409853 (.leaf 17) (.leaf 18)))) (.branch 134 461793 (.branch 127 466444 (.branch 128 455868 (.leaf 19) (.leaf 20)) (.branch 128 460274 (.leaf 21) (.leaf 22))) (.branch 127 459276 (.branch 128 455524 (.leaf 23) (.leaf 24)) (.branch 128 460790 (.leaf 25) (.branch 108 415256 (.leaf 26) (.leaf 27))))))))
def triangleTree : Tree := (.branch 118 377635 (.leaf 28) (.branch 118 429014 (.branch 134 422695 (.leaf 30) (.branch 134 479935 (.branch 135 428146 (.leaf 32) (.branch 135 477975 (.branch 127 505606 (.branch 125 504749 (.branch 106 391870 (.leaf 36) (.branch 106 439913 (.branch 113 387847 (.leaf 38) (.branch 113 433960 (.branch 85 332546 (.leaf 40) (.branch 85 371080 (.branch 101 332546 (.leaf 42) (.branch 101 371080 (.branch 122 488945 (.branch 130 485285 (.branch 108 404368 (.leaf 46) (.branch 108 438545 (.branch 111 405838 (.leaf 48) (.branch 111 435977 (.branch 126 484079 (.leaf 50) (.branch 126 516107 (.branch 74 286013 (.leaf 52) (.branch 74 307641 (.branch 79 290076 (.leaf 54) (.branch 79 305259 (.branch 118 396302 (.leaf 56) (.branch 118 411832 (.branch 134 444048 (.leaf 58) (.branch 134 459188 (.branch 135 445274 (.leaf 60) (.branch 135 459069 (.branch 86 329750 (.leaf 62) (.branch 86 340702 (.branch 100 351691 (.leaf 64) (.branch 100 352781 (.branch 69 305372 (.leaf 66) (.leaf 67)) (.leaf 65))) (.leaf 63))) (.leaf 61))) (.leaf 59))) (.leaf 57))) (.leaf 55))) (.leaf 53))) (.leaf 51))) (.leaf 49))) (.leaf 47))) (.leaf 45)) (.leaf 44)) (.leaf 43))) (.leaf 41))) (.leaf 39))) (.leaf 37))) (.leaf 35)) (.leaf 34)) (.leaf 33))) (.leaf 31))) (.leaf 29)))
end DiskCovering.N30.Lower.B17.Ordered.Arcs
