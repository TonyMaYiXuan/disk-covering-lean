module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook
meta import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLong
open DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing

def row0:Page:={DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.row10 with m:=8,roofs:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.row10.roofs.map (fun r=>if r.kind=2 then {r with cents:=r.cents+21300} else r)}
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem paid0:row0.certified=true:=by native_decide

def row1:Page:={DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.row11 with m:=8,roofs:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.row11.roofs.map (fun r=>if r.kind=2 then {r with cents:=r.cents+21300} else r)}
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem paid1:row1.certified=true:=by native_decide

def row2:Page:={DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.row12 with m:=8,roofs:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.row12.roofs.map (fun r=>if r.kind=2 then {r with cents:=r.cents+21300} else r)}
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem paid2:row2.certified=true:=by native_decide

def rows:List Page:=[row0,row1,row2]
set_option maxRecDepth 100000 in
theorem all_windows:∀(m:Fin 9) (e:Option Ix) (w:Fin 4),let g:Layout:=⟨m,e,w⟩
    longCase g → rows.any (fun r=>decide (valid g r))=true:=by native_decide

theorem page (g:Layout) (scope:legal g):∃p:Page,valid g p ∧ p.certified=true:=by
  rcases scope with small|big
  · obtain ⟨p,h,v⟩:=List.any_eq_true.mp (DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.cases_checked g.m g.mark g.hat small)
    exact ⟨p,of_decide_eq_true v,DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook.supported p h⟩
  · obtain ⟨p,h,v⟩:=List.any_eq_true.mp (all_windows g.m g.mark g.hat big)
    refine ⟨p,of_decide_eq_true v,?_⟩
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact paid0
    · exact paid1
    · exact paid2
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLong
