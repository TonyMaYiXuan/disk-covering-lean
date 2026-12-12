module

public import DiskCovering.N29.Lower.B16.K11.AnchorInput
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
meta import DiskCovering.N29.Lower.B16.K11.AnchorInput

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct

open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Fin.NatCast

abbrev Face := Site × Site × Site

def sites (f : Face) : Finset Site := {f.1, f.2.1, f.2.2}

def visit (w : S → Nat) : Array Face :=
  ((List.finRange 11).flatMap fun j =>
    (List.range (w j)).map (fun k => ownerTriangle w ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w j.val+k : Nat) : Fin 16)) ++
      [shellTriangle w j]).toArray

def corners (w : S → Nat) (j : Fin 27) : Face := (visit w).getD j.val (0,0,0)

def atFace (w : S → Nat) (j : Fin 27) : Fin 27 :=
  let wanted := sites (corners w j)
  let ordered := table w
  ((List.finRange 27).find? fun i => decide (wanted = sites (ordered.get i))).getD 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- The checked ticket order is a permutation of the atlas of original faces,
with a genuine three-site triangle at each of the 27 positions. -/
theorem anchor_faces :
    ((List.finRange 9312).filter (fun i => (anchored i).isSome)).length = 308 ∧
    ∀ i : Id, (anchored i).isSome = true → (visit (g i)).size = 27 ∧
      (∀ j : Fin 27, (sites (corners (g i) j)).card = 3 ∧
        sites (corners (g i) j) = sites ((table (g i)).get (atFace (g i) j))) ∧
      (List.ofFn (atFace (g i))).Nodup := by native_decide

theorem face_permutation (i : Id) (live : (anchored i).isSome = true) :
    Function.Bijective (atFace (g i)) := by
  have injective := List.nodup_ofFn.mp (anchor_faces.2 i live).2.2
  exact ⟨injective, Finite.injective_iff_surjective.mp injective⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
