module

public import DiskCovering.N29.Lower.B17.K10.BoxOrdinary

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

def anchors := (List.finRange 17).flatMap fun i=>[unit i.val (17+i.val),unit i.val (17+(i+1).val)]
def earLegs (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  [unit 46 17,unit 46 18,unit 46 19,unit 47 (34+e.val),unit 47 17,unit 47 19]
def central (k : Fin 471) (j : Fin 12) := ((List.finRange 12).filter (fun v=>decide (v∈Central.Classification.SeventeenCentral.Network.faceAt k j))).map (fun v=>unit (73+j.val) (34+v.val))
def legs (k : Fin 471) (e : Central.Classification.SeventeenCentral.Annular.ShellSlot) (B : Window) : List Leg :=
  (((anchors++earLegs e)++(List.finRange 10).flatMap (seam B e))++(List.finRange 12).flatMap (central k))++
    ((List.finRange 17).filter (fun j=>decide (2≤j.val))).flatMap (ordinary B e)

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.row in
theorem anchor_paid (P : Drawn T) (q : Leg) (m : q∈anchors) : Priced P.points r q := by
  have legal : ∀ z∈anchors,z.cost=1 ∧ (z.a,z.b)∈Central.Classification.SeventeenCentral.SourceRods.anchors := by
    intro z hz;obtain ⟨i,_,leg⟩:=List.mem_flatMap.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl|rfl <;> fin_cases i <;> decide
  obtain ⟨cost,edge⟩:=legal q m
  have rod : (q.a, q.b) ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word)) := by
    unfold Central.Classification.SeventeenCentral.SourceRods.rods
    exact Finset.mem_union.mpr (Or.inl edge)
  simpa only [Priced, cost, Nat.cast_one, one_mul] using P.bounds (q.a, q.b) rod

theorem first_two (P : Drawn T) (q : Leg) (m : q∈earLegs (ear src)) : Priced P.points r q := by
  let e:=ear src
  have first : Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern e T.word) 0={Central.Classification.SeventeenCentral.Annular.o 0,Central.Classification.SeventeenCentral.Annular.o 1,Central.Classification.SeventeenCentral.Annular.o 2}:=rfl
  have second:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ear_face T.pattern e T.word
  have facts : ∀ e : Central.Classification.SeventeenCentral.Annular.ShellSlot,∀ q∈earLegs e,q.cost=1 ∧
      ((q.a=46 ∧ ∃ v∈({Central.Classification.SeventeenCentral.Annular.o 0,Central.Classification.SeventeenCentral.Annular.o 1,Central.Classification.SeventeenCentral.Annular.o 2}:Finset (Fin 29)),q.b=17+v.val) ∨
      (q.a=47 ∧ ∃ v∈({DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell e,Central.Classification.SeventeenCentral.Annular.o 0,Central.Classification.SeventeenCentral.Annular.o 2}:Finset (Fin 29)),q.b=17+v.val)) := by
    intro e q mem
    simp only [earLegs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first | (fin_cases e <;> decide)
  obtain ⟨cost,mode⟩:=facts e q m
  unfold Priced;rw [cost,Nat.cast_one,one_mul]
  rcases mode with ⟨pos,v,member,addr⟩|⟨pos,v,member,addr⟩
  · rw [pos,addr];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P 0 v (first.symm ▸ member)
  · rw [pos,addr];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P 1 v (second.symm ▸ member)

theorem central_paid (P : Drawn T) (j : Fin 12) (q : Leg) (m : q∈central T.pattern j) : Priced P.points r q := by
  obtain ⟨v,mv,rfl⟩:=List.mem_map.mp m
  have incl:=of_decide_eq_true (List.mem_filter.mp mv).2
  let i : Fin 39:=⟨27+j.val,by have b:=j.isLt;omega⟩
  have face : Central.Classification.SeventeenCentral.Annular.inner v∈Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i :=by
    rw [show Central.Classification.SeventeenCentral.SourceRods.row (packet T.pattern (ear src) T.word) i=_ from row_center _ _ _ j,source_order]
    exact Finset.mem_image_of_mem _ incl
  have charge:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P i (Central.Classification.SeventeenCentral.Annular.inner v) face
  have idx : (Central.Classification.SeventeenCentral.Annular.inner v).val=17+v.val:= (by decide : ∀ i : Fin 12,(Central.Classification.SeventeenCentral.Annular.inner i).val=17+i.val) v
  simpa only [Priced,unit,Nat.cast_one,one_mul,i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.center,idx,←Nat.add_assoc] using charge

theorem every_leg (P : Drawn T) (hr : 0≤r) (B : Window) (inB : inside B T.word) (q : Leg)
    (mem : q∈legs T.pattern (ear src) B) : Priced P.points r q := by
  simp only [legs,List.mem_append] at mem
  rcases mem with (((a|b)|c)|d)|f
  · exact anchor_paid P q a
  · exact first_two P q b
  · obtain ⟨t,_,yes⟩:=List.mem_flatMap.mp c;exact seam_paid P hr B inB t q yes
  · obtain ⟨j,_,yes⟩:=List.mem_flatMap.mp d;exact central_paid P j q yes
  · obtain ⟨j,valid,yes⟩:=List.mem_flatMap.mp f
    exact ordinary_paid P hr B inB j (of_decide_eq_true (List.mem_filter.mp valid).2) q yes

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
