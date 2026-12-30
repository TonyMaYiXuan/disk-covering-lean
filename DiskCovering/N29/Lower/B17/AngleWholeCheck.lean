module

public import DiskCovering.N29.Lower.B17.AngleWholeProbe
public import DiskCovering.N29.Lower.B17.AngleExtremaProvider
meta import DiskCovering.N29.Lower.B17.AngleWholeProbe
meta import DiskCovering.N29.Lower.B17.AngleExtremaProvider

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole
open Valence.B17Unit22.ValenceBudget (shell)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.FanRate Valence.B17Unit22.ValenceBudget.FanRate Fan.B17Unit22.FanSample Exact.Interval.ScalarTrigInterval

open Valence.B17Unit22.ValenceBudget.Refit
def plan (i : Nat) : Valence.B17Unit22.ValenceBudget.Refit.Policy := policies[i]?.getD default
def sign (t : Valence.B17Unit22.ValenceBudget.Refit.Policy) (s : Step) := (Valence.B17Unit22.ValenceBudget.Blend.qr t.price (17+s.shell),(slots s).map (fun j=>decide (j=1)))
def preparedPort (p : Pack) : Matrix 31 :=
  let halves : Vector (Vector Int 256) 32 := Vector.ofFn fun a => Vector.ofFn fun i => p.half i a
  Vector.ofFn fun a => Vector.ofFn fun b =>
    meet fun i : Fin 256 => -((halves.get a).get i + (halves.get b).get i)

private theorem preparedPort_eq (p : Pack) : preparedPort p = p.port := by
  simp only [preparedPort, Valence.B17Unit22.ValenceBudget.FanRate.Pack.port, Exact.Certificate.FiniteTable.vector_get_ofFn]

def preparedEdge (qs : List Quote) (d : ℚ) : Matrix 31 :=
  let lo := left qs d
  let hi := right qs d
  Vector.ofFn fun a => Vector.ofFn fun b => mix d lo hi a b

def preparedFare (c : Curves) (d : ℚ) (s : Step) : Matrix 31 :=
  let normal := preparedEdge c.ordinary d
  let jump := preparedEdge c.jump d
  let path := ((slots s).map fun j => if j=1 then jump else normal)
  let port := preparedPort (pricePack d)
  match path with
  | [] => Vector.ofFn fun a => Vector.ofFn fun b => max 0 (value port a b)
  | h::tail =>
    let tariff := accumulate h tail
    Vector.ofFn fun a => Vector.ofFn fun b => max (value tariff a b) (value port a b)

private theorem preparedFare_eq (c : Curves) (d : ℚ) (s : Step) :
    preparedFare c d s = fare c d s := by
  have rows (j : Nat) :
      (if j=1 then preparedEdge c.jump d else preparedEdge c.ordinary d) =
        edge (c.rows j) d := by
    by_cases h : j=1 <;> simp [h, preparedEdge, edge, DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Curves.rows]
  unfold preparedFare fare
  simp only [rows, preparedPort_eq]
  cases h : slots s <;> simp only [List.map_nil, List.map_cons, Fan.B17Unit22.FanCoarse.estimateFor, h]

@[noinline] def tables : Array (Matrix 31) := pool.map fun (i,s) =>
  preparedFare DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank (Valence.B17Unit22.ValenceBudget.Blend.qr (plan i).price (17+s.shell)) s
theorem tables_eq : tables = pool.map (fun (i,s) =>
    fare DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank (Valence.B17Unit22.ValenceBudget.Blend.qr (plan i).price (17+s.shell)) s) := by
  simp only [tables, preparedFare_eq]

def location (t : Valence.B17Unit22.ValenceBudget.Refit.Policy) (s : Step) :=
  let key := sign t s
  pool.toList.findIdx fun (i,z) => decide (key=sign (plan i) z)
def cached (t : Valence.B17Unit22.ValenceBudget.Refit.Policy) (s : Step) := tables[location t s]?.getD (matrix 31 #[] 0)
def «matches» (t : Valence.B17Unit22.ValenceBudget.Refit.Policy) (s : Step) := (pool[location t s]?).any fun (i,z)=>decide (sign t s=sign (plan i) z)
def book (t : Valence.B17Unit22.ValenceBudget.Refit.Policy) (w : List Int) := match runs w with
  | []=>false
  | h::tail=>(insideCheck w && outerRows w) && compatible supports t w &&
    (h::tail).all (fun s=>eligible DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Extrema.bank (Valence.B17Unit22.ValenceBudget.Blend.qr t.price (17+s.shell)) w s && «matches» t s) && decide (
      joined h.last tail h.first ∧ ((h::tail).flatMap slots).Perm (1::ordinary) ∧
      ceilingAt supports t w<2*(price:ℚ)*piBounds.lo+(lower (cached t h) (tail.map (cached t)):ℚ)/unit)

def chartCheck (p : Valence.B17Unit22.ValenceBudget.Grid.Terms × Int) : Bool := p.1.bound p.2

def routeCheckAt (i k : Nat) (o : Option (List Int)) : Bool :=
  match o with
  | some w => Valence.B17Unit22.ValenceBudget.Refit.remaining w i && decide (k < policies.size) && book (plan k) w
  | none => false

def routeCheck (p : Nat × Nat) : Bool := routeCheckAt p.1 p.2 words[p.1]?

def checkSlice {α : Type} (xs : List α) (p : α → Bool) (width block : ℕ) : Bool :=
  ((xs.drop (width * block)).take width).all p

theorem all_of_slices {α : Type} (xs : List α) (p : α → Bool) {width n : ℕ}
    (positive : 0 < width) (cover : xs.length ≤ width * n)
    (checked : ∀ block : Fin n, checkSlice xs p width block.val = true) :
    xs.all p = true := by
  apply List.all_eq_true.mpr
  intro x member
  obtain ⟨i, hi, equal⟩ := List.mem_iff_getElem.mp member
  have blocks : i / width < n := (Nat.div_lt_iff_lt_mul positive).2
    (by rw [Nat.mul_comm]; exact hi.trans_le cover)
  have index := Nat.mod_add_div i width
  have offset : i % width < ((xs.drop (width * (i / width))).take width).length := by
    rw [List.length_take, Nat.lt_min, List.length_drop]
    exact ⟨Nat.mod_lt i positive, by omega⟩
  have localMem : x ∈ (xs.drop (width * (i / width))).take width := by
    apply List.mem_of_getElem (i := i % width) (h := offset)
    simp only [List.getElem_take, List.getElem_drop]
    have same : width * (i / width) + i % width = i := by omega
    simpa only [same] using equal
  exact List.all_eq_true.mp (checked ⟨i / width, blocks⟩) x localMem

end DiskCovering.N29.Lower.B17.B17Unit22.ValenceBudget.AngleRate.Whole
