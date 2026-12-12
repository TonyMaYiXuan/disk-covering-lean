module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelFaces
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Outer

@[expose] public section

/-! Exhaust all admissible locations of the single omitted owner in each
canonical word. A route always checks its original positive legs once. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WheelAtlas

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FanBook DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WheelFaces

def word (i : Fin 674) : Word := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordTest.digits (Words.NineExterior.Outer.data.keys.getD i.val 0)

def possible (w : Word) : Option (Fin 15) → Bool
  | none => true
  | some p => (List.finRange 9).any (fun i => (List.range (w i)).any (fun k =>
      decide (0<k ∧ slot w i k=p)))

def allMarks : List (Option (Fin 15)) := none :: (List.finRange 15).map some

structure Group where
  route : Route
  marks : List (Option (Fin 15))

def Group.test (w : Word) (g : Group) : Bool :=
  (equalWord g.route.word w && g.route.check) && g.marks.all (fun tip =>
    (List.finRange (entry g.route.source).stars).all (fun f =>
      fitsMark g.route.word tip g.route.choice[f.val]!))

structure Row where
  index : Fin 674
  groups : List Group

def Row.test (r : Row) : Bool :=
  r.groups.all (Group.test (word r.index)) && allMarks.all (fun p =>
    !(possible (word r.index) p) || r.groups.any (fun g => decide (p∈g.marks)))

theorem genuine {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (B : Book C T) : possible w B.mark = true := by
  cases e : B.mark with
  | none => rfl
  | some p =>
    obtain ⟨i,k,pos,len,h⟩ := B.inside p e
    exact List.any_eq_true.mpr ⟨i,List.mem_finRange i,
      List.any_eq_true.mpr ⟨k,List.mem_range.mpr len,decide_eq_true ⟨pos,h⟩⟩⟩

theorem all_marks (p : Option (Fin 15)) : p∈allMarks := by
  cases p with
  | none => simp [allMarks]
  | some i => simp [allMarks,List.mem_finRange]

theorem contradicts {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (r : Row) (checked : r.test=true) (binding : w=word r.index)
    (B : Book C T) (spokes : Spokes T) : False := by
  obtain ⟨prices,cover⟩ := Bool.and_eq_true_iff.mp checked
  have covered := List.all_eq_true.mp cover B.mark (all_marks _)
  have allowed : possible (word r.index) B.mark=true := binding ▸ genuine B
  simp only [allowed,Bool.not_true,Bool.false_or] at covered
  obtain ⟨g,used,hmark⟩ := List.any_eq_true.mp covered
  obtain ⟨pair,marks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp prices g used)
  obtain ⟨eqWord,good⟩ := Bool.and_eq_true_iff.mp pair
  have eqn : g.route.word=w := (equalWord_sound eqWord).trans binding.symm
  subst eqn
  have paid := List.all_eq_true.mp marks B.mark (of_decide_eq_true hmark)
  obtain ⟨m,alignment⟩ := g.route.exists_aligned T T.count
  exact original_impossible ⟨g.route.source,g.route.realize good T m alignment (fun f =>
    available B spokes _ (List.all_eq_true.mp paid f (List.mem_finRange f)))⟩

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WheelAtlas
