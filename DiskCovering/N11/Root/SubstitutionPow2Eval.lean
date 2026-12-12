module

public import DiskCovering.N11.Root.SubstitutionCore

@[expose] public section

namespace DiskCovering.N11.Root.RootSubstitution11

open Exact.Root.BoundedPolynomialCircuit

/-! Horner evaluation at a power-of-two base, using the primitive integer
    left shift instead of repeated multiplication by the large base. -/
def evalCoefficientsIntPow2 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a::cs, bits => a + Int.shiftLeft (evalCoefficientsIntPow2 cs bits) bits

theorem evalCoefficientsIntPow2_eq_evaluate (cs : List ℤ) (bits : ℕ) :
    evalCoefficientsIntPow2 cs bits = Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate cs ((2^bits : ℕ) : ℤ) := by
  induction cs with
  | nil => simp [evalCoefficientsIntPow2, Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate]
  | cons a cs ih =>
      simp only [evalCoefficientsIntPow2, Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate, ih]
      change a + (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate cs ((2^bits : ℕ) : ℤ) <<< bits) = _
      rw [Int.shiftLeft_eq']
      simp only [Int.cast_id]
      ring

def evalExprIntPow2 : Expr → ℕ → ℤ
  | .atom cs, bits => evalCoefficientsIntPow2 cs bits
  | .add p q, bits => evalExprIntPow2 p bits + evalExprIntPow2 q bits
  | .mul p q, bits => evalExprIntPow2 p bits * evalExprIntPow2 q bits
  | .neg p, bits => -evalExprIntPow2 p bits

theorem evalExprIntPow2_eq_evaluate (e : Expr) (bits : ℕ) :
    evalExprIntPow2 e bits = e.evaluate ((2^bits : ℕ) : ℤ) := by
  induction e with
  | atom cs => exact evalCoefficientsIntPow2_eq_evaluate cs bits
  | add p q ihp ihq => simp [evalExprIntPow2, Exact.Root.BoundedPolynomialCircuit.Expr.evaluate, ihp, ihq]
  | mul p q ihp ihq => simp [evalExprIntPow2, Exact.Root.BoundedPolynomialCircuit.Expr.evaluate, ihp, ihq]
  | neg p ih => simp [evalExprIntPow2, Exact.Root.BoundedPolynomialCircuit.Expr.evaluate, ih]

theorem evalCoefficientsIntPow2_scale (m : ℤ) (cs : List ℤ) (bits : ℕ) :
    evalCoefficientsIntPow2 (Exact.Root.BoundedPolynomialCircuit.Coefficients.scale m cs) bits =
      m * evalCoefficientsIntPow2 cs bits := by
  rw [evalCoefficientsIntPow2_eq_evaluate, Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate_scale,
    evalCoefficientsIntPow2_eq_evaluate]
  rfl

theorem evalExprIntPow2_pow_atom (cs : List ℤ) (n bits : ℕ) :
    evalExprIntPow2 (Exact.Root.BoundedPolynomialCircuit.Expr.pow (.atom cs) n) bits =
      (evalCoefficientsIntPow2 cs bits)^n := by
  induction n with
  | zero => simp [Exact.Root.BoundedPolynomialCircuit.Expr.pow, evalExprIntPow2, evalCoefficientsIntPow2, Int.shiftLeft]
  | succ n ih =>
      simp [Exact.Root.BoundedPolynomialCircuit.Expr.pow, evalExprIntPow2, ih]
      ring

def evalGroupIntPow2 (g : Group) (kind : Fin 3) (bits : ℕ)
    (aValue cValue dValue : ℤ) : ℤ :=
  (multiplier g kind * evalCoefficientsIntPow2 g.coefficients bits) *
    (aValue^g.xPower * cValue^g.bPower * dValue^(26-g.xPower-g.bPower))

theorem evalExprIntPow2_groupExpr (a c d : List ℤ) (g : Group)
    (kind : Fin 3) (bits : ℕ) :
    evalExprIntPow2 (groupExpr a c d g kind) bits =
      evalGroupIntPow2 g kind bits (evalCoefficientsIntPow2 a bits)
        (evalCoefficientsIntPow2 c bits) (evalCoefficientsIntPow2 d bits) := by
  simp only [groupExpr, evalExprIntPow2, evalCoefficientsIntPow2_scale,
    evalExprIntPow2_pow_atom]
  dsimp [evalGroupIntPow2]
  ring

def evalHomogeneousIntPow2 (a c d : List ℤ) (kind : Fin 3)
    (aValue cValue dValue : ℤ) (bits : ℕ) : List Group → ℤ
  | [] => 0
  | g::gs => evalGroupIntPow2 g kind bits aValue cValue dValue +
      evalHomogeneousIntPow2 a c d kind aValue cValue dValue bits gs

theorem evalHomogeneousIntPow2_eq (a c d : List ℤ) (groups : List Group)
    (kind : Fin 3) (bits : ℕ) :
    evalHomogeneousIntPow2 a c d kind
      (evalCoefficientsIntPow2 a bits) (evalCoefficientsIntPow2 c bits)
      (evalCoefficientsIntPow2 d bits) bits groups =
    evalExprIntPow2 (homogeneousExpr a c d kind groups) bits := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalHomogeneousIntPow2, homogeneousExpr, evalExprIntPow2]
      rw [← evalExprIntPow2_groupExpr, ih]

private theorem coefficients_evaluate_append (xs ys : List ℤ) (x : ℤ) :
    Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate (xs ++ ys) x =
      Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate xs x + x ^ xs.length * Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate ys x := by
  induction xs with
  | nil => simp [Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate]
  | cons a xs ih =>
      simp only [List.cons_append, Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate, List.length_cons, ih]
      rw [pow_succ']
      ring

private theorem evalCoefficientsIntPow2_append (xs ys : List ℤ) (bits : ℕ) :
    evalCoefficientsIntPow2 (xs ++ ys) bits =
      evalCoefficientsIntPow2 xs bits +
        ((evalCoefficientsIntPow2 ys bits) <<< (xs.length * bits)) := by
  rw [evalCoefficientsIntPow2_eq_evaluate, evalCoefficientsIntPow2_eq_evaluate,
    evalCoefficientsIntPow2_eq_evaluate, coefficients_evaluate_append]
  have hs : (Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate ys ((2 ^ bits : ℕ) : ℤ) <<< (xs.length * bits)) =
      ((2 ^ bits : ℕ) : ℤ) ^ xs.length * Exact.Root.BoundedPolynomialCircuit.Coefficients.evaluate ys ((2 ^ bits : ℕ) : ℤ) := by
    rw [Int.shiftLeft_eq']
    push_cast
    rw [← pow_mul, mul_comm bits xs.length]
    ring
  rw [hs]

def evalTreePow2Aux (bits : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | _, [x] => x
  | 0, xs => evalCoefficientsIntPow2 xs bits
  | fuel + 1, xs =>
      let n := xs.length
      if n ≤ 32 then evalCoefficientsIntPow2 xs bits
      else
        let m := n / 2
        evalTreePow2Aux bits fuel (xs.take m) +
          ((evalTreePow2Aux bits fuel (xs.drop m)) <<< (m * bits))

def evalTreePow2 (bits : ℕ) (xs : List ℤ) : ℤ :=
  evalTreePow2Aux bits 30 xs

theorem evalTreePow2Aux_eq (bits fuel : ℕ) (xs : List ℤ) :
    evalTreePow2Aux bits fuel xs = evalCoefficientsIntPow2 xs bits := by
  induction fuel generalizing xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons a xs =>
          cases xs with
          | nil => simp [evalTreePow2Aux, evalCoefficientsIntPow2, Int.shiftLeft]
          | cons _ _ => rfl
  | succ fuel ih =>
      cases xs with
      | nil => rfl
      | cons a xs =>
          cases xs with
          | nil => simp [evalTreePow2Aux, evalCoefficientsIntPow2, Int.shiftLeft]
          | cons b ys =>
              dsimp only [evalTreePow2Aux]
              split_ifs with h
              · rfl
              · set zs := a :: b :: ys
                set m := zs.length / 2
                have hm : m ≤ zs.length := Nat.div_le_self _ _
                rw [ih (zs.take m), ih (zs.drop m)]
                have hlen : (zs.take m).length = m := List.length_take_of_le hm
                have hApp := evalCoefficientsIntPow2_append (zs.take m) (zs.drop m) bits
                rw [hlen] at hApp
                rw [← hApp, List.take_append_drop]

theorem evalTreePow2_eq (bits : ℕ) (xs : List ℤ) :
    evalTreePow2 bits xs = evalCoefficientsIntPow2 xs bits :=
  evalTreePow2Aux_eq bits 30 xs

def powTableAux (v : ℤ) : ℕ → ℤ → Array ℤ → Array ℤ
  | 0, _, acc => acc
  | n + 1, cur, acc => powTableAux v n (cur * v) (acc.push cur)

def powTable (v : ℤ) (maxDeg : ℕ) : Array ℤ :=
  powTableAux v (maxDeg + 1) 1 #[]

private theorem powTableAux_props (v : ℤ) (n start : ℕ) (acc : Array ℤ)
    (hs : acc.size = start) (hacc : ∀ j, (hj : j < acc.size) → acc[j] = v ^ j) :
    (powTableAux v n (v ^ start) acc).size = start + n ∧
      ∀ j, (hj : j < (powTableAux v n (v ^ start) acc).size) →
        (powTableAux v n (v ^ start) acc)[j] = v ^ j := by
  induction n generalizing start acc with
  | zero =>
      simpa [powTableAux, hs] using hacc
  | succ n ih =>
      have hp : v ^ start * v = v ^ (start + 1) := by rw [pow_succ]
      have hs' : (acc.push (v ^ start)).size = start + 1 := by simp [hs]
      have hacc' : ∀ j, (hj : j < (acc.push (v ^ start)).size) →
          (acc.push (v ^ start))[j] = v ^ j := by
        intro j hj
        rw [Array.getElem_push]
        split_ifs with hlt
        · exact hacc j hlt
        · have hj' : j < start + 1 := by simpa [hs] using hj
          have hlt' : ¬ j < start := by simpa [hs] using hlt
          have hjeq : j = start := by omega
          subst hjeq
          rfl
      have hres := ih (start + 1) (acc.push (v ^ start)) hs' hacc'
      simpa [powTableAux, hp, Nat.add_assoc, Nat.add_comm 1 n] using hres

theorem powTable_size (v : ℤ) (maxDeg : ℕ) : (powTable v maxDeg).size = maxDeg + 1 := by
  have h0 : v ^ 0 = 1 := pow_zero v
  have h := powTableAux_props v (maxDeg + 1) 0 #[] rfl (fun j hj => by simp at hj)
  rw [h0] at h
  simpa [powTable] using h.1

theorem powTable_get (v : ℤ) (maxDeg k : ℕ) (hk : k < maxDeg + 1) :
    (powTable v maxDeg)[k]'(by rw [powTable_size]; exact hk) = v ^ k := by
  have h0 : v ^ 0 = 1 := pow_zero v
  have h := powTableAux_props v (maxDeg + 1) 0 #[] rfl (fun j hj => by simp at hj)
  rw [h0] at h
  have hlt : k < (powTableAux v (maxDeg + 1) 1 #[]).size := by
    change k < (powTable v maxDeg).size
    rw [powTable_size]
    exact hk
  exact h.2 k hlt

private def arrGet (a : Array ℤ) (i : ℕ) : ℤ :=
  if h : i < a.size then a[i] else 0

def addGridCell (xp bp : ℕ) (v : ℤ) (arr : Array ℤ) : Array ℤ :=
  if xp < 27 ∧ bp < 27 then
    let idx := 27 * xp + bp
    if h : idx < arr.size then arr.set idx (arr[idx] + v) else arr
  else arr

private theorem addGridCell_size (xp bp : ℕ) (v : ℤ) (arr : Array ℤ) :
    (addGridCell xp bp v arr).size = arr.size := by
  dsimp only [addGridCell]
  split_ifs <;> simp

private theorem addGridCell_get (xp bp xp' bp' : ℕ) (v : ℤ) (arr : Array ℤ)
    (hsz : arr.size = 729) (h1 : xp' < 27) (h2 : bp' < 27) :
    arrGet (addGridCell xp bp v arr) (27 * xp' + bp') =
      arrGet arr (27 * xp' + bp') + (if xp = xp' ∧ bp = bp' then v else 0) := by
  by_cases hxy : xp < 27 ∧ bp < 27
  · have hlt : 27 * xp + bp < arr.size := by rw [hsz]; omega
    have hlt' : 27 * xp' + bp' < arr.size := by rw [hsz]; omega
    have heq : addGridCell xp bp v arr = arr.set (27 * xp + bp) (arr[27 * xp + bp] + v) hlt := by
      simp [addGridCell, hxy, hlt]
    rw [heq]
    simp only [arrGet, Array.size_set, hlt', ↓reduceDIte]
    by_cases hidx : 27 * xp + bp = 27 * xp' + bp'
    · have hpair : xp = xp' ∧ bp = bp' := by omega
      simp [hpair]
    · have hpair : ¬ (xp = xp' ∧ bp = bp') := by
        intro ⟨e1, e2⟩; subst e1; subst e2; exact hidx rfl
      rw [Array.getElem_set_ne hlt hlt' hidx]
      simp [hpair]
  · have heq : addGridCell xp bp v arr = arr := by simp [addGridCell, hxy]
    have hpair : ¬ (xp = xp' ∧ bp = bp') := by
      intro ⟨e1, e2⟩; subst e1; subst e2; exact hxy ⟨h1, h2⟩
    rw [heq]
    simp [hpair]

def buildGridAux (kind : Fin 3) (bits : ℕ) : List Group → Array ℤ → Array ℤ
  | [], acc => acc
  | g :: gs, acc =>
      let k := multiplier g kind
      if k == 0 then buildGridAux kind bits gs acc
      else
        let v := k * evalTreePow2 bits g.coefficients
        buildGridAux kind bits gs (addGridCell g.xPower g.bPower v acc)

private def evalGroupCell (g : Group) (kind : Fin 3) (bits xp bp : ℕ) : ℤ :=
  if g.xPower = xp ∧ g.bPower = bp then
    multiplier g kind * evalCoefficientsIntPow2 g.coefficients bits
  else 0

private def sumGroupCells (kind : Fin 3) (bits xp bp : ℕ) : List Group → ℤ
  | [] => 0
  | g :: gs => evalGroupCell g kind bits xp bp + sumGroupCells kind bits xp bp gs

private theorem buildGridAux_size (kind : Fin 3) (bits : ℕ) (gs : List Group) (acc : Array ℤ) :
    (buildGridAux kind bits gs acc).size = acc.size := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      dsimp only [buildGridAux]
      split_ifs
      · exact ih acc
      · rw [ih, addGridCell_size]

private theorem buildGridAux_get (kind : Fin 3) (bits : ℕ) (gs : List Group) (acc : Array ℤ)
    (hsz : acc.size = 729) (xp bp : ℕ) (h1 : xp < 27) (h2 : bp < 27) :
    arrGet (buildGridAux kind bits gs acc) (27 * xp + bp) =
      arrGet acc (27 * xp + bp) + sumGroupCells kind bits xp bp gs := by
  induction gs generalizing acc with
  | nil => simp [buildGridAux, sumGroupCells]
  | cons g gs ih =>
      dsimp only [buildGridAux, sumGroupCells]
      split_ifs with hk
      · have hk0 : multiplier g kind = 0 := by simpa using hk
        rw [ih acc hsz]
        simp [evalGroupCell, hk0]
      · set v := multiplier g kind * evalTreePow2 bits g.coefficients
        have hsz' : (addGridCell g.xPower g.bPower v acc).size = 729 := by
          rw [addGridCell_size, hsz]
        rw [ih _ hsz', addGridCell_get g.xPower g.bPower xp bp v acc hsz h1 h2]
        have hv : v = multiplier g kind * evalCoefficientsIntPow2 g.coefficients bits := by
          simp [v, evalTreePow2_eq]
        dsimp only [evalGroupCell]
        split_ifs <;> simp [hv, add_assoc]

def evalRowFwd (grid cPows : Array ℤ) (dVal : ℤ) (xp : ℕ) (hsz : grid.size = 729)
    (hc : cPows.size = 27) (hxp : xp ≤ 26) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
      let prev := evalRowFwd grid cPows dVal xp hsz hc hxp n
      let bp := n
      let term :=
        if hbp : bp < 27 then
          grid[27 * xp + bp]'(by rw [hsz]; omega) * cPows[bp]'(by rw [hc]; exact hbp)
        else 0
      prev * dVal + term

private theorem evalRowFwd_eq (grid cPows : Array ℤ) (cVal dVal : ℤ) (xp : ℕ)
    (hsz : grid.size = 729) (hc : cPows.size = 27)
    (hcp : ∀ k, (hk : k < 27) → cPows[k]'(by rw [hc]; exact hk) = cVal ^ k)
    (hxp : xp ≤ 26) (n : ℕ) (hn : n ≤ 27) :
    evalRowFwd grid cPows dVal xp hsz hc hxp n =
      ∑ j ∈ Finset.range n,
        arrGet grid (27 * xp + j) * cVal ^ j * dVal ^ (n - 1 - j) := by
  induction n with
  | zero => simp [evalRowFwd]
  | succ n ih =>
      have hn' : n ≤ 27 := by omega
      have hnt : n < 27 := by omega
      dsimp only [evalRowFwd]
      rw [ih hn', Finset.sum_range_succ, Finset.sum_mul]
      have hs1 : ∑ x ∈ Finset.range n,
          arrGet grid (27 * xp + x) * cVal ^ x * dVal ^ (n - 1 - x) * dVal =
          ∑ x ∈ Finset.range n,
            arrGet grid (27 * xp + x) * cVal ^ x * dVal ^ (n + 1 - 1 - x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxm : x < n := Finset.mem_range.mp hx
        have hexp : n + 1 - 1 - x = (n - 1 - x) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hs1]
      have hltg : 27 * xp + n < grid.size := by rw [hsz]; omega
      have h0 : n + 1 - 1 - n = 0 := by omega
      have hlast : (if hbp : n < 27 then
          grid[27 * xp + n]'(by rw [hsz]; omega) * cPows[n]'(by rw [hc]; exact hbp) else 0) =
          arrGet grid (27 * xp + n) * cVal ^ n * dVal ^ (n + 1 - 1 - n) := by
        simp only [hnt, ↓reduceDIte, hcp n hnt, h0, pow_zero, mul_one, arrGet, hltg]
      rw [hlast]

def evalOuterFwd (grid cPows : Array ℤ) (aVal dVal : ℤ) (hsz : grid.size = 729)
    (hc : cPows.size = 27) : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
      let prev := evalOuterFwd grid cPows aVal dVal hsz hc m
      let xp := 26 - m
      let rowVal :=
        if hxp : xp ≤ 26 then
          evalRowFwd grid cPows dVal xp hsz hc hxp (26 - xp + 1)
        else 0
      prev * aVal + rowVal

private theorem evalOuterFwd_eq (grid cPows : Array ℤ) (aVal cVal dVal : ℤ)
    (hsz : grid.size = 729) (hc : cPows.size = 27)
    (hcp : ∀ k, (hk : k < 27) → cPows[k]'(by rw [hc]; exact hk) = cVal ^ k)
    (m : ℕ) (hm : m ≤ 27) :
    evalOuterFwd grid cPows aVal dVal hsz hc m =
      ∑ k ∈ Finset.range m,
        ∑ j ∈ Finset.range (26 - (26 - k) + 1),
          arrGet grid (27 * (26 - k) + j) *
            (aVal ^ (m - 1 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j)) := by
  induction m with
  | zero => simp [evalOuterFwd]
  | succ m ih =>
      have hm' : m ≤ 27 := by omega
      dsimp only [evalOuterFwd]
      rw [ih hm', Finset.sum_range_succ, Finset.sum_mul]
      have hs1 : ∑ k ∈ Finset.range m,
          (∑ j ∈ Finset.range (26 - (26 - k) + 1),
            arrGet grid (27 * (26 - k) + j) *
              (aVal ^ (m - 1 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j))) * aVal =
          ∑ k ∈ Finset.range m,
            ∑ j ∈ Finset.range (26 - (26 - k) + 1),
              arrGet grid (27 * (26 - k) + j) *
                (aVal ^ (m + 1 - 1 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        have hexp : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hs1]
      have hxp : 26 - m ≤ 26 := by omega
      simp only [hxp, ↓reduceDIte]
      rw [evalRowFwd_eq grid cPows cVal dVal (26 - m) hsz hc hcp hxp (26 - (26 - m) + 1) (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have h0 : m + 1 - 1 - m = 0 := by omega
      have hexp2 : 26 - (26 - m) + 1 - 1 - j = 26 - (26 - m) - j := by omega
      rw [h0, pow_zero, hexp2]
      ring

def evalHornerFast (a c d : List ℤ) (kind : Fin 3) (bits : ℕ) (groups : List Group) : ℤ :=
  let aVal := evalTreePow2 bits a
  let cVal := evalTreePow2 bits c
  let dVal := evalTreePow2 bits d
  let cPows := powTable cVal 26
  let grid := buildGridAux kind bits groups (Array.replicate 729 0)
  if hsz : grid.size = 729 then
    if hc : cPows.size = 27 then
      evalOuterFwd grid cPows aVal dVal hsz hc 27
    else 0
  else 0

private theorem evalGroupIntPow2_eq_double_sum (g : Group) (kind : Fin 3) (bits : ℕ)
    (aVal cVal dVal : ℤ) (hdeg : g.xPower + g.bPower ≤ 26) :
    ∑ k ∈ Finset.range 27,
      ∑ j ∈ Finset.range (26 - (26 - k) + 1),
        evalGroupCell g kind bits (26 - k) j *
          (aVal ^ (26 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j)) =
      evalGroupIntPow2 g kind bits aVal cVal dVal := by
  have hk_mem : 26 - g.xPower ∈ Finset.range 27 := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (26 - g.xPower)]
  · have hxp : 26 - (26 - g.xPower) = g.xPower := by omega
    rw [hxp]
    have hj_mem : g.bPower ∈ Finset.range (26 - g.xPower + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single g.bPower]
    · simp [evalGroupCell, evalGroupIntPow2]
    · intro j _ hne
      simp [evalGroupCell, Ne.symm hne]
    · intro habs; exact False.elim (habs hj_mem)
  · intro k hk hne
    have hkm : k < 27 := Finset.mem_range.mp hk
    apply Finset.sum_eq_zero
    intro j _
    have hxne : g.xPower ≠ 26 - k := by omega
    simp [evalGroupCell, hxne]
  · intro habs; exact False.elim (habs hk_mem)

private theorem double_sum_sumGroupCells_eq (gs : List Group) (kind : Fin 3) (bits : ℕ)
    (aVal cVal dVal : ℤ) (hdeg : ∀ g ∈ gs, g.xPower + g.bPower ≤ 26)
    (a c d : List ℤ) :
    ∑ k ∈ Finset.range 27,
      ∑ j ∈ Finset.range (26 - (26 - k) + 1),
        sumGroupCells kind bits (26 - k) j gs *
          (aVal ^ (26 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j)) =
      evalHomogeneousIntPow2 a c d kind aVal cVal dVal bits gs := by
  induction gs with
  | nil => simp [sumGroupCells, evalHomogeneousIntPow2]
  | cons g gs ih =>
      have hg : g.xPower + g.bPower ≤ 26 := hdeg g (by simp)
      have hgs : ∀ g' ∈ gs, g'.xPower + g'.bPower ≤ 26 := fun g' hg' => hdeg g' (by simp [hg'])
      simp only [sumGroupCells, add_mul, Finset.sum_add_distrib, evalHomogeneousIntPow2]
      rw [evalGroupIntPow2_eq_double_sum g kind bits aVal cVal dVal hg, ih hgs]

theorem evalHornerFast_eq (a c d : List ℤ) (kind : Fin 3) (bits : ℕ) (groups : List Group)
    (hdeg : ∀ g ∈ groups, g.xPower + g.bPower ≤ 26) :
    evalHornerFast a c d kind bits groups =
      evalHomogeneousIntPow2 a c d kind
        (evalCoefficientsIntPow2 a bits)
        (evalCoefficientsIntPow2 c bits)
        (evalCoefficientsIntPow2 d bits) bits groups := by
  dsimp only [evalHornerFast]
  set aVal := evalTreePow2 bits a
  set cVal := evalTreePow2 bits c
  set dVal := evalTreePow2 bits d
  set cPows := powTable cVal 26
  set grid := buildGridAux kind bits groups (Array.replicate 729 0)
  have hsz : grid.size = 729 := by
    change (buildGridAux kind bits groups (Array.replicate 729 0)).size = 729
    rw [buildGridAux_size, Array.size_replicate]
  have hc : cPows.size = 27 := by
    change (powTable cVal 26).size = 27
    rw [powTable_size]
  simp only [hsz, hc, ↓reduceDIte]
  have hcp : ∀ k, (hk : k < 27) → cPows[k]'(by rw [hc]; exact hk) = cVal ^ k := by
    intro k hk
    exact powTable_get cVal 26 k hk
  rw [evalOuterFwd_eq grid cPows aVal cVal dVal hsz hc hcp 27 (le_refl 27)]
  have hgrid : ∀ k, k < 27 → ∀ j, j < 26 - (26 - k) + 1 →
      arrGet grid (27 * (26 - k) + j) =
        sumGroupCells kind bits (26 - k) j groups := by
    intro k hk j hj
    have h := buildGridAux_get kind bits groups (Array.replicate 729 0)
      (Array.size_replicate) (26 - k) j (by omega) (by omega)
    have h0 : arrGet (Array.replicate 729 (0 : ℤ)) (27 * (26 - k) + j) = 0 := by
      simp [arrGet]
    rw [h0, zero_add] at h
    exact h
  have hsum :
      ∑ k ∈ Finset.range 27,
        ∑ j ∈ Finset.range (26 - (26 - k) + 1),
          arrGet grid (27 * (26 - k) + j) *
            (aVal ^ (27 - 1 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j)) =
      ∑ k ∈ Finset.range 27,
        ∑ j ∈ Finset.range (26 - (26 - k) + 1),
          sumGroupCells kind bits (26 - k) j groups *
            (aVal ^ (26 - k) * cVal ^ j * dVal ^ (26 - (26 - k) - j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk27 : k < 27 := Finset.mem_range.mp hk
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < 26 - (26 - k) + 1 := Finset.mem_range.mp hj
    rw [hgrid k hk27 j hj']
  rw [hsum, double_sum_sumGroupCells_eq groups kind bits aVal cVal dVal hdeg a c d]
  dsimp only [aVal, cVal, dVal]
  rw [evalTreePow2_eq, evalTreePow2_eq, evalTreePow2_eq]

def evalHomogeneousFast (a c d : List ℤ) (kind : Fin 3) (bits : ℕ) (groups : List Group) : ℤ :=
  if _ : groups.all (fun g => decide (g.xPower + g.bPower ≤ 26)) then
    evalHornerFast a c d kind bits groups
  else
    evalHomogeneousIntPow2 a c d kind
      (evalCoefficientsIntPow2 a bits) (evalCoefficientsIntPow2 c bits) (evalCoefficientsIntPow2 d bits)
      bits groups

theorem evalHomogeneousFast_eq (a c d : List ℤ) (kind : Fin 3) (bits : ℕ) (groups : List Group) :
    evalHomogeneousFast a c d kind bits groups =
      evalHomogeneousIntPow2 a c d kind
        (evalCoefficientsIntPow2 a bits) (evalCoefficientsIntPow2 c bits) (evalCoefficientsIntPow2 d bits)
        bits groups := by
  dsimp only [evalHomogeneousFast]
  split_ifs with hDeg
  · apply evalHornerFast_eq
    intro g hg
    exact of_decide_eq_true (List.all_eq_true.mp hDeg g hg)
  · rfl

def splitUnsignedAux (bits : ℕ) : ℕ → ℕ → ℤ → List ℤ
  | 0, _, _ => []
  | _, 0, _ => []
  | _, 1, x => [x]
  | fuel + 1, n, x =>
      if x == 0 then []
      else
        let m := n / 2
        let s := m * bits
        let hi := x >>> s
        let lo := x - (hi <<< s)
        let loList := splitUnsignedAux bits fuel m lo
        if hi == 0 then loList
        else
          let pad := loList.length
          loList ++ List.replicate (m - pad) 0 ++ splitUnsignedAux bits fuel (n - m) hi

def normalizeBalancedFast (B halfB : ℤ) (carry : ℤ) : List ℤ → List ℤ
  | [] =>
      if carry == 0 then []
      else if carry > halfB then (carry - B) :: [1]
      else if carry <= -halfB then (carry + B) :: [-1]
      else [carry]
  | d :: ds =>
      let v := d + carry
      if v > halfB then (v - B) :: normalizeBalancedFast B halfB 1 ds
      else if v <= -halfB then (v + B) :: normalizeBalancedFast B halfB (-1) ds
      else v :: normalizeBalancedFast B halfB 0 ds

def stripZerosRev : List ℤ → List ℤ
  | [] => []
  | 0 :: xs => stripZerosRev xs
  | xs => xs

def unpackDcBalanced (bits maxDigits : ℕ) (x : ℤ) : List ℤ :=
  let B : ℤ := (1 : ℤ) <<< bits
  let halfB : ℤ := (1 : ℤ) <<< (bits - 1)
  let raw :=
    if x >= 0 then
      splitUnsignedAux bits 30 maxDigits x
    else
      (splitUnsignedAux bits 30 maxDigits (-x)).map (-·)
  let bal := normalizeBalancedFast B halfB 0 raw
  (stripZerosRev bal.reverse).reverse

def computeQuotFast (p a c d : List ℤ) (groups : List Group)
    (kind : Fin 3) (bits maxDigits : ℕ) : List ℤ :=
  let pVal := evalTreePow2 bits p
  let nVal := evalHomogeneousFast a c d kind bits groups
  unpackDcBalanced bits maxDigits (nVal / pVal)

def evalResidueIntPow2 (p a c d : List ℤ) (groups : List Group)
    (quotient : List ℤ) (kind : Fin 3) (bits : ℕ) : ℤ :=
  let pValue := evalTreePow2 bits p
  let quotientValue := evalTreePow2 bits quotient
  evalHomogeneousFast a c d kind bits groups -
    pValue * quotientValue

theorem evalResidueIntPow2_eq (p a c d : List ℤ) (groups : List Group)
    (quotient : List ℤ) (kind : Fin 3) (bits : ℕ) :
    evalResidueIntPow2 p a c d groups quotient kind bits =
      evalExprIntPow2 (residueExpr p a c d groups quotient kind) bits := by
  simp only [evalResidueIntPow2, evalTreePow2_eq, evalHomogeneousFast_eq,
    residueExpr, evalExprIntPow2, evalHomogeneousIntPow2_eq]
  ring

/-- The same exact large-base certificate check specialized to `2^bits`.
    Its evaluator uses binary shifts, so the finite gate does not build an
    enormous product at every Horner step. -/
def checkPow2 (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (bits : ℕ) : Bool :=
  decide (∀ kind, (residueExpr p a c d groups (quotient kind) kind).bound < 2^bits) &&
  decide (∀ kind,
    evalResidueIntPow2 p a c d groups (quotient kind) kind bits = 0)

theorem checkPow2_sound (p a c d : List ℤ) (groups : List Group)
    (quotient : Fin 3 → List ℤ) (bits : ℕ)
    (hcheck : checkPow2 p a c d groups quotient bits = true)
    {K : Type*} [CommRing K] (r : K) (kind : Fin 3) :
    (residueExpr p a c d groups (quotient kind) kind).evaluate r = 0 := by
  have h : (∀ k, (residueExpr p a c d groups (quotient k) k).bound < 2^bits) ∧
      (∀ k, evalResidueIntPow2 p a c d groups (quotient k) k bits = 0) := by
    simpa only [checkPow2, Bool.and_eq_true, decide_eq_true_eq] using hcheck
  apply Exact.Root.BoundedPolynomialCircuit.Expr.identically_zero_of_checked_evaluation _ (2^bits) (Nat.two_pow_pos _)
    (h.1 kind) _ r
  calc
    _ = evalExprIntPow2 (residueExpr p a c d groups (quotient kind) kind) bits :=
      (evalExprIntPow2_eq_evaluate _ _).symm
    _ = evalResidueIntPow2 p a c d groups (quotient kind) kind bits :=
      (evalResidueIntPow2_eq p a c d groups (quotient kind) kind bits).symm
    _ = 0 := h.2 kind


end DiskCovering.N11.Root.RootSubstitution11
