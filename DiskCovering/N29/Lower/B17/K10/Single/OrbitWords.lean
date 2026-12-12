module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset word)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22

/-- The low two bits are the clipped owner's offset. Each of the ten fan advances has two bits. -/
def packed (w : List Int) : Nat :=
  let x:=w.toArray
  let d:=fun j : Fin 10=>(x.getD (j.val+1) 0 - x.getD j.val 0 - (if j.val=0 then 1 else 0)).toNat
  (-(x.getD 0 0)).toNat+4*(∑ j : Fin 10,d j*4^j.val)

def restored (code : Nat) := earWord (List.ofFn (fun j : Fin 10=>code/4^(j.val+1)%4)) (code%4)
def book : Array Nat := (DiskCovering.N29.Lower.B17.B17Unit22.words.map packed).toArray
attribute [irreducible] book

set_option maxRecDepth 1000000 in
theorem faithful : DiskCovering.N29.Lower.B17.B17Unit22.words.all (fun row=>decide (restored (packed row)=row))=true := by native_decide

set_option maxRecDepth 1000000 in
theorem full_book : book.size=179256 := by native_decide

theorem at_slot {w : List Int} (good : w∈DiskCovering.N29.Lower.B17.B17Unit22.words) :
    ∃ i : Fin book.size,restored book[i.val]=w := by
  have inBook : packed w∈book:=by
    unfold book
    simpa using (List.mem_map.mpr ⟨w,good,rfl⟩ : packed w∈DiskCovering.N29.Lower.B17.B17Unit22.words.map packed)
  obtain ⟨i,lt,eq⟩:=Array.getElem_of_mem inBook
  refine ⟨⟨i,lt⟩,?_⟩
  rw [eq]
  exact of_decide_eq_true (List.all_eq_true.mp faithful w good)

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem actual_slot (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (p : Central.Classification.SeventeenCentral.Catalog.Pose) : ∃ i : Fin book.size,
    (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p).cuts=(restored book[i.val]).toArray := by
  let side:=oriented C.cumulative p
  have good : usedWord side (word E)∈DiskCovering.N29.Lower.B17.B17Unit22.words:=by
    cases side <;> simp [usedWord,ok,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.belongs ok]
  obtain ⟨i,eq⟩:=at_slot good
  exact ⟨i,congrArg List.toArray eq.symm⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits
