module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RolePrices.Zero11RoleBank

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenTerminal
open MarkedEars.MarkedLayout Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalPrices DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def pinCheck (C : MarkedEars.MarkedGram.ResponseFee) (size : Nat) (d : MarkedEars.MarkedGram.ZRow) : Bool :=
  decide (0 < (1024 : Nat) ∧ (1024 : Nat) ≤ 1024 ∧ MarkedEars.MarkedGram.grid > 0 ∧ size = 157 ∧ d.size = 17 ∧
    C.originalCost + (MarkedEars.MarkedResponse.diagonalSum d (List.finRange 17) : ℚ) < MarkedEars.MarkedGram.grid * target) &&
  Energy.Schur.Exact.HermitianSchur.check (Classification.UnifiedKernels.HermitianBudget.scale (2^17 : ℚ) (MarkedEars.MarkedResponse.reverseTerms
    ((C.retained ++ MarkedEars.MarkedResponse.diagonal d (List.finRange 17)) ++
      Classification.UnifiedKernels.HermitianBudget.scale (-(MarkedEars.MarkedGram.grid : ℚ)) MarkedEars.MarkedResponse.objective)))

private theorem pin_irrel (p1 p2 : Rings.RingArea.Packet)
    (h1 : p1.rodGrid = p2.rodGrid) (h2 : p1.rod = p2.rod)
    (h3 : p1.pinGrid = p2.pinGrid) (h4 : p1.cells = p2.cells) :
    MarkedEars.MarkedResponse.edges p1 = MarkedEars.MarkedResponse.edges p2 := by
  cases p1; cases p2; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

theorem pinCheck_sound (w : Code 11) (fs : List Triangle) (weights : Array Nat) (d : MarkedEars.MarkedGram.ZRow)
    (yes : pinCheck (MarkedEars.MarkedGram.responseFee w fs weights) weights.size d = true) :
    accepts w fs weights d = true := by
  apply Bool.or_eq_true_iff.mpr
  refine Or.inl ?_
  have hedges : MarkedEars.MarkedResponse.edges (state w fs 1024 weights MarkedEars.MarkedGram.grid d) =
      MarkedEars.MarkedResponse.edges (state w fs 1024 weights MarkedEars.MarkedGram.grid #[]) :=
    pin_irrel _ _ rfl rfl rfl rfl
  unfold MarkedEars.MarkedResponse.check MarkedEars.MarkedResponse.normalized MarkedEars.MarkedResponse.target
  rw [hedges]
  unfold pinCheck MarkedEars.MarkedGram.responseFee at yes
  generalize MarkedEars.MarkedResponse.edges (state w fs 1024 weights MarkedEars.MarkedGram.grid #[]) = wires at yes ⊢
  dsimp only [state] at yes ⊢
  exact yes

def findPhase (predicate : MarkedEars.MarkedGram.ZRow → Bool)
    (P Q : MarkedEars.MarkedGram.ZMatrix) (weights : Array Nat) :
    Nat → Nat → MarkedEars.MarkedGram.ZMatrix → Option MarkedEars.MarkedGram.ZRow
  | 0, _, _ => none
  | n + 1, d, V =>
    let next := MarkedEars.MarkedGram.sweep Q V 8
    if d ∈ ([2, 4, 8, 16, 32, 64] : List Nat) then
      let answer := shifted weights (MarkedEars.MarkedGram.phases P next 8)
      if predicate answer then some answer else findPhase predicate P Q weights n (d + 1) next
    else findPhase predicate P Q weights n (d + 1) next

theorem findPhase_valid (f : MarkedEars.MarkedGram.ZRow → Bool)
    (P Q : MarkedEars.MarkedGram.ZMatrix) (weights : Array Nat)
    (d : MarkedEars.MarkedGram.ZRow) (n pos : Nat) (V : MarkedEars.MarkedGram.ZMatrix)
    (found : findPhase f P Q weights n pos V = some d) : f d = true := by
  induction n generalizing pos V with
  | zero => simp [findPhase] at found
  | succ n ih =>
    simp only [findPhase] at found
    split at found
    · split at found
      next h => exact Option.some.inj found ▸ h
      next _ => exact ih _ _ found
    · exact ih _ _ found

def findPhaseWith (w : Code 11) (fs : List Triangle) (weights : Array Nat)
    (fee : MarkedEars.MarkedGram.ResponseFee) (seed : MarkedEars.MarkedGram.ZMatrix) :
    Option MarkedEars.MarkedGram.ZRow :=
  let P := MarkedEars.MarkedGram.response (rods w fs) weights
  let Q := MarkedEars.MarkedGram.short P
  findPhase (pinCheck fee weights.size) P Q weights 64 1 seed

theorem findPhaseWith_sound {w : Code 11} {fs : List Triangle} {weights : Array Nat}
    {seed : MarkedEars.MarkedGram.ZMatrix} {d : MarkedEars.MarkedGram.ZRow}
    (ok : findPhaseWith w fs weights (MarkedEars.MarkedGram.responseFee w fs weights) seed = some d) :
    accepts w fs weights d = true :=
  pinCheck_sound w fs weights d (findPhase_valid _ _ _ _ _ _ _ _ ok)

def paidFast (w : Code 11) (fs : List Triangle) (rates : List (Nat × Nat)) (other : Bool) (c : Selector) : Bool :=
  [false, true].any fun up =>
    let ws := rodsAt rates c up
    let fee := MarkedEars.MarkedGram.responseFee w fs ws
    if other then
      (findPhaseWith w fs ws fee MarkedEars.MarkedBook.seed).isSome
    else
      pinCheck fee ws.size (propose w fs ws c)

theorem paidFast_sound {w : Code 11} {fs : List Triangle} {rates : List (Nat × Nat)} {other : Bool} {c : Selector}
    (checked : paidFast w fs rates other c = true) : ∃ ws d, accepts w fs ws d = true := by
  obtain ⟨up, _, trial⟩ := List.any_eq_true.mp checked
  dsimp only at trial
  cases other with
  | false =>
    exact ⟨rodsAt rates c up, _, pinCheck_sound _ _ _ _ trial⟩
  | true =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp trial
    exact ⟨rodsAt rates c up, d, findPhaseWith_sound hd⟩

def axis (m : Fin 664) (s : Motion 11) (flip : Bool) :=
  (cellsOf m).all (fun t=>decide (pulled s flip t∈eleven m))

def candidate (m : Fin 664) (w : Code 11) (s : Motion 11) (flip : Bool) (selectors : List Selector) (tab : Table) :=
  if axis m s flip then
    let fs:=cellsOf m
    let moved:=copyWord w s
    let rates:=field (features moved fs) tab
    [false,true].any fun other=>selectors.any (paidFast moved fs rates other)
  else false

def symmetries (m : Fin 664) :=
  ((rotations 11).flatMap (fun s=>[(s,false),(s,true)])).filter (fun (s,b)=>axis m s b)

/-- Try the canonical receiver first, retaining every other admissible orientation as a fallback. -/
def preferred (actions : List (Motion 11×Bool)) (w : Code 11) :=
  let tagged:=actions.map fun a=>(signature (movingWord w a.1),a)
  let lowest:=tagged.foldl (fun n a=>min n a.1) (4^11)
  ((tagged.filter (fun a=>a.1==lowest))++(tagged.filter (fun a=>a.1!=lowest))).map Prod.snd

/-- The same finite H is required in both frames. All true price candidates on a disk are
offered to every surviving receiver word, independently of the calibration examples. -/
def prepared (m : Fin 664) := (Certificates.Eleven.RolePrices.Zero11RoleBank.index[m.val]?).map fun b=>
  (b.selectors,trained (cellsOf m) b.observations)

def attempted (m : Fin 664) : Code 11→Bool :=
  let actions:=symmetries m
  let bank:=prepared m
  fun w=>bank.any (fun (ss,tab)=>(preferred actions w).any fun (s,flip)=>candidate m w s flip ss tab)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem no_candidate {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p (eleven m) inside) (S : Synchronized M P hk p whole w)
    (no : ears M.diagram=0) (s : Motion 11) (flip : Bool) (ss : List Selector) (tab : Table) :
    candidate m w s flip ss tab=false:=by
  cases ha:axis m s flip with
  | false=>simp [candidate,ha]
  | true=>
    have typed (t : Triangle) (ht:t∈cellsOf m) : pulled s flip t∈eleven m:=
      of_decide_eq_true (List.all_eq_true.mp ha t ht)
    cases hr:candidate m w s flip ss tab with
    | false=>rfl
    | true=>
      simp only [candidate,ha,ite_true] at hr
      obtain ⟨other,_,found⟩:=List.any_eq_true.mp hr
      obtain ⟨c,_,used⟩:=List.any_eq_true.mp found
      obtain ⟨ws,d,ok⟩:=paidFast_sound used
      exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod.actual M P hk hb hm whole N S no s flip (cellsOf m) typed ws d ok)

include hm hb in
theorem physical {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p (eleven m) inside) (S : Synchronized M P hk p whole w)
    (no : ears M.diagram=0) : attempted m w=false:=by
  cases yes:attempted m w with
  | false=>rfl
  | true=>
    cases h:prepared m with
    | none=>simp [attempted,h] at yes
    | some pair=>
      rcases pair with ⟨ss,tab⟩
      simp only [attempted,h,Option.any_some] at yes
      obtain ⟨⟨s,flip⟩,_,accepted⟩:=List.any_eq_true.mp yes
      rw [no_candidate M P hk hb hm whole N S no s flip ss tab] at accepted
      exact Bool.noConfusion accepted

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenTerminal
