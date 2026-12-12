module

public import DiskCovering.Energy.Graph.RoundedSchur
meta import DiskCovering.Energy.Graph.RoundedSchur

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenResponseData
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur
open scoped BigOperators

abbrev V := Fin 17
abbrev Port := Fin 7
abbrev Rod := Fin 20
abbrev Pair := Fin 17
def scale : ℕ := 106156922693081528480
def rodTable : Vector (V × V) 20 := ⟨#[(8,7),(8,6),(8,0),(9,7),(9,2),(9,3),(10,0),(10,1),(11,1),(11,2),(12,2),(12,3),(13,3),(13,4),(14,4),(14,5),(15,5),(15,6),(16,6),(16,0)], by decide⟩

def rod (i : Rod) : V × V := rodTable[i.val]'i.isLt
def massTable : Vector ℕ 20 := ⟨#[3829307832616167360,3510198846564820080,2552871888410778240,3829307832616167360,2552871888410778240,3510198846564820080,6488549383044061360,5743961748924251040,5743961748924251040,6488549383044061360,5424852762872903760,5637592086907135280,7339506679180987440,6275810059009829840,6275810059009829840,6275810059009829840,6275810059009829840,7339506679180987440,5637592086907135280,5424852762872903760], by decide⟩

def mass (i : Rod) : ℕ := massTable[i.val]'i.isLt
def pairTable : Vector (Port × Port) 17 := ⟨#[(0,1),(0,2),(0,3),(0,5),(0,6),(1,2),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(5,6)], by decide⟩

def pair (i : Fin 17) : Port × Port := pairTable[i.val]'i.isLt
def stiffnessTable : Vector ℕ 17 := ⟨#[2931325326599042520,111822396538478400,80985876882352200,286775036773030080,2829174712367656770,2829174712367656770,286775036773030080,80985876882352200,111822396538478400,3050006255837169360,152601203864197440,210706273583239680,3137905029504914920,110519383332944520,152601203864197440,3137905029504914920,3050006255837169360], by decide⟩

def stiffness (i : Fin 17) : ℕ := stiffnessTable[i.val]'i.isLt
def anchor (i : Port) : V := ⟨10+i.val,by omega⟩
def portPair (q : Pair) := (anchor (pair q).1,anchor (pair q).2)

def net {E : Type} [Fintype E] (e : E → V × V) (w : E → ℕ) : Energy.Graph.RoundedSchur.Matrix 17 :=
  fun i j => ∑ t, if (e t).1=(e t).2 then 0 else
    (if (e t).1=i ∧ (e t).2=j then w t else 0)+(if (e t).1=j ∧ (e t).2=i then w t else 0)
def input := net rod mass
def boundary := net portPair stiffness
def order := List.range 10
theorem mass_sum : ∑ e,mass e=scale := by native_decide
theorem well_formed : WellFormed input := by native_decide
def check : Bool := match runIndices order input with
  | none => false
  | some W => decide (∀ i j : V,W i j=boundary i j)
theorem checked : check=true := by native_decide

end DiskCovering.N24.Lower.B15.Radial.SevenResponseData
