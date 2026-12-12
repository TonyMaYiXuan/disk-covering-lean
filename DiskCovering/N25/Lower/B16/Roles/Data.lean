module

public import DiskCovering.N25.Lower.B16.Roles.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Roles

/-- Each original role stores one change of frame and one geometric route.
The finite gate only tests this selected map and its original face incidences. -/
def entries : List (List Entry) := [
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.angular 0⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨2,false,some 0,.angular 0⟩, ⟨0,false,some 3,.bypass 3 (2,3,4)⟩, ⟨4,false,some 0,.angular 0⟩, ⟨0,false,some 5,.bypass 5 (4,5,6)⟩, ⟨6,false,some 0,.angular 0⟩, ⟨0,false,some 7,.bypass 7 (0,6,7)⟩, ⟨0,false,none,.angular 1⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.angular 2⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨2,true,some 0,.angular 2⟩, ⟨0,false,some 3,.bypass 3 (2,3,4)⟩, ⟨0,false,some 4,.angular 3⟩, ⟨0,false,some 5,.angular 4⟩, ⟨2,true,some 4,.angular 3⟩, ⟨0,false,some 7,.bypass 7 (0,6,7)⟩, ⟨0,false,none,.angular 5⟩],
  [⟨0,false,some 0,.angular 14⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨0,false,some 2,.angular 6⟩, ⟨0,false,some 3,.angular 7⟩, ⟨0,false,some 4,.bypass 4 (3,4,5)⟩, ⟨0,true,some 3,.angular 7⟩, ⟨0,true,some 2,.angular 6⟩, ⟨0,false,some 7,.bypass 7 (0,6,7)⟩, ⟨0,false,none,.angular 8⟩],
  [⟨0,false,some 0,.pocket 0⟩, ⟨0,false,some 1,.pocket 0⟩, ⟨0,false,some 2,.pocket 0⟩, ⟨0,false,some 3,.pocket 0⟩, ⟨0,false,some 4,.pocket 0⟩, ⟨0,false,some 5,.pocket 0⟩, ⟨0,false,some 6,.pocket 0⟩, ⟨0,false,some 7,.pocket 0⟩, ⟨0,false,none,.pocket 0⟩],
  [⟨0,false,some 0,.planar⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨0,false,some 2,.angular 15⟩, ⟨0,false,some 3,.angular 9⟩, ⟨0,false,some 4,.angular 10⟩, ⟨0,true,some 3,.angular 9⟩, ⟨0,true,some 2,.angular 15⟩, ⟨0,false,some 7,.bypass 7 (0,6,7)⟩, ⟨0,false,none,.planar⟩],
  [⟨0,false,some 0,.angular 16⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨0,false,some 2,.angular 17⟩, ⟨5,true,some 2,.angular 17⟩, ⟨0,false,some 4,.bypass 4 (3,4,5)⟩, ⟨5,true,some 0,.angular 16⟩, ⟨0,false,some 6,.angular 11⟩, ⟨5,true,some 6,.angular 11⟩, ⟨0,false,none,.angular 18⟩],
  [⟨0,false,some 0,.angular 12⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨2,true,some 0,.angular 12⟩, ⟨0,false,some 3,.angular 13⟩, ⟨4,false,some 0,.angular 12⟩, ⟨0,false,some 5,.bypass 5 (4,5,6)⟩, ⟨6,true,some 0,.angular 12⟩, ⟨4,false,some 3,.angular 13⟩, ⟨0,false,none,.angular 19⟩],
  [⟨0,false,some 0,.planar⟩, ⟨0,false,some 1,.bypass 1 (0,1,2)⟩, ⟨2,true,some 0,.planar⟩, ⟨0,false,some 3,.planar⟩, ⟨0,false,some 4,.angular 20⟩, ⟨0,false,some 5,.angular 21⟩, ⟨2,true,some 4,.angular 20⟩, ⟨2,true,some 3,.planar⟩, ⟨0,false,none,.planar⟩],
  [⟨0,false,some 0,.wheel⟩, ⟨0,false,some 1,.wheel⟩, ⟨0,false,some 2,.wheel⟩, ⟨0,false,some 3,.wheel⟩, ⟨0,false,some 4,.wheel⟩, ⟨0,false,some 5,.wheel⟩, ⟨0,false,some 6,.wheel⟩, ⟨0,false,some 7,.wheel⟩, ⟨0,false,none,.wheel⟩]
  ]

def lookup (r : Row) (d : Fin 9) : Entry :=
  (entries[r.val]?.getD [])[d.val]?.getD default

end DiskCovering.N25.Lower.B16.Roles
