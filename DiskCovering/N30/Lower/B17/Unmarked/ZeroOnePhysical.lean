module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.OneRules.Zero11OneRoleBook
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenTerminal

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroOnePhysical
open DiskCovering.N30.Lower.B17.Unmarked.ZeroOneRoles DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh MarkedEars.MarkedLayout
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

abbrev Group:=Nat×Nat×Nat
def groups (m : Fin 664) := (Certificates.Eleven.OneRules.Zero11OneRoleBook.selected m.val).foldl (init:=( {} : Std.HashMap Group (List Choice))) fun h c=>
  let k:Group:=(c.table,c.step,c.amount)
  h.insert k (c::h.getD k [])

def rounded (rates : List Nat) (step amount : Nat) (up : Bool):Array Nat:=
  let den:=10000*step
  let v:=rates.map fun x=>if up then (1024*x*amount+den-1)/den else (2048*x*amount+den)/(2*den)
  (v.take 67++v.drop 106++(v.drop 67).take 39).toArray

def cost (w : Code 11) (fs : List Triangle) (ws : Array Nat) (options : List Choice) :=
  let fee := MarkedEars.MarkedGram.responseFee w fs ws
  options.any (fun c => Eleven.ZeroElevenTerminal.pinCheck fee ws.size (diagonal ws c)) ||
    (Eleven.ZeroElevenTerminal.findPhaseWith w fs ws fee MarkedEars.MarkedBook.seed).isSome

def cellsTable : Array (List Triangle) := Array.ofFn cellsOf
def groupsTable : Array (List (Group × List Choice)) := Array.ofFn (fun m : Fin 664 => (groups m).toList)
def symTable : Array (List (Motion 11 × Bool)) := Array.ofFn Eleven.ZeroElevenTerminal.symmetries

def trial (m : Fin 664) (w : Code 11) (s : Motion 11) (flip : Bool) :=
  let grps := groupsTable[m.val]'(by simp [groupsTable])
  if grps.isEmpty then false
  else if !Eleven.ZeroElevenTerminal.axis m s flip then false
  else
    let fs := cellsTable[m.val]'(by simp [cellsTable])
    let moved := copyWord w s
    let names := field m moved fs
    grps.any fun (key, options) =>
      let rates := names.map (tariff (Certificates.Eleven.OneRules.Zero11OneRoleBook.book.getD key.1 {}))
      [false, true].any fun up =>
        let wv := rounded rates key.2.1 key.2.2 up
        cost moved fs wv options

def attempted (m : Fin 664) (w : Code 11) :=
  if (groupsTable[m.val]'(by simp [groupsTable])).isEmpty then false
  else (Eleven.ZeroElevenTerminal.preferred (symTable[m.val]'(by simp [symTable])) w).any (fun (s, b) => trial m w s b)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p (eleven m) inside) (S : Synchronized M P hk p whole w)
    (none : ears M.diagram=0) : attempted m w=false:=by
  cases ans : attempted m w with
  | false => rfl
  | true =>
    unfold attempted at ans
    split at ans
    · cases ans
    · obtain ⟨⟨s, flip⟩, _, t⟩ := List.any_eq_true.mp ans
      unfold trial at t
      dsimp only at t
      split at t
      · cases t
      · split at t
        · cases t
        · rename_i haxis
          have real : Eleven.ZeroElevenTerminal.axis m s flip = true := by
            cases ha : Eleven.ZeroElevenTerminal.axis m s flip <;> simp_all
          obtain ⟨⟨key, ps⟩, _, ok⟩ := List.any_eq_true.mp t
          obtain ⟨up, _, paid⟩ := List.any_eq_true.mp ok
          have hfs : cellsTable[m.val]'(by simp [cellsTable]) = cellsOf m := by simp [cellsTable]
          rw [hfs] at paid
          have source (g : Triangle) (mem : g ∈ cellsOf m) : pulled s flip g ∈ eleven m :=
            of_decide_eq_true (List.all_eq_true.mp real g mem)
          apply False.elim
          rcases Bool.or_eq_true_iff.mp paid with given | found
          · obtain ⟨r, _, yes⟩ := List.any_eq_true.mp given
            exact DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod.actual M P hk hb hm whole N S none s flip (cellsOf m) source _ _
              (Eleven.ZeroElevenTerminal.pinCheck_sound _ _ _ _ yes)
          · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp found
            exact DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod.actual M P hk hb hm whole N S none s flip (cellsOf m) source _ _
              (Eleven.ZeroElevenTerminal.findPhaseWith_sound hd)

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroOnePhysical
