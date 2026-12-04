-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

-- Edge CNFs for the untrusted search (bcpTrail, findEquivs) and the checked functions
-- (V.reduceBy, V.substBy). Run by scripts/run-solve-tests.py; stdout is compared with expected.txt.
import SolveMain
open Std Std.Sat ArenaReplay

def mkC (ls : List Int) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals (ls.map fun i => (i.natAbs, decide (i > 0)))
def mkF (cs : List (List Int)) : CNF Nat := ⟨(cs.map mkC).toArray⟩

def showL (l : Literal Nat) : String := (if l.2 then "" else "-") ++ toString l.1
def showC (c : CNF.Clause Nat) : String := " ".intercalate (c.literals.map showL)
def showF (f : CNF Nat) : String := "; ".intercalate (f.clauses.toList.map showC)
def showE (e : V.Equiv) : String := s!"{e.v}={showL e.l}@{e.i},{e.j}"

def run1 (name : String) (f : CNF Nat) : IO Unit := do
  let (tr, cf) := bcpTrail f
  let es := findEquivs f
  let r := V.reduceBy f tr.toList
  let s := V.substBy f es.toList
  IO.println s!"{name}: trail=[{" ".intercalate (tr.toList.map fun (l, i) => s!"{showL l}@{i}")}] conflict={cf} equivs=[{" ".intercalate (es.toList.map showE)}]"
  IO.println s!"  reduceBy=[{showF r}]  substBy=[{showF s}]"

def edgeMain : IO Unit := do
  run1 "empty-cnf" (mkF [])
  run1 "empty-clause" (mkF [[], [1, 2], [-1, -2]])
  run1 "empty-clause-unit" (mkF [[1], [], [-1, 2]])
  run1 "no-units" (mkF [[1, 2], [-1, -2], [2, 3]])
  run1 "dup-bin" (mkF [[1, 2], [-1, -2], [1, 2], [-2, -1], [3, 4], [-3, -4]])
  run1 "dup-bin-rev" (mkF [[-1, -2], [1, 2], [-2, -1], [2, 1]])
  run1 "xx" (mkF [[1, 1], [-1, -1], [2, 2], [-2, -2], [1, 2], [-1, -2]])
  run1 "xx-mixed" (mkF [[3, 3], [-3, -3], [-3, -3]])
  run1 "taut" (mkF [[1, -1], [-1, 1], [2, -2], [1, 2], [-1, -2]])
  run1 "unit-rep" (mkF [[1], [1], [-1, 2], [1]])
  run1 "unit-conflict" (mkF [[1], [1], [-1]])
  run1 "unit-dup-lit" (mkF [[-1], [1, 1, 2], [-2, 1, 1]])
  run1 "bigvar" (mkF [[1000], [-1000, 5], [7, 3000], [-7, -3000]])
  run1 "var0" (mkF [[0, 1], [-1, 0], [0]])
  run1 "chain" (mkF [[1, 2], [-1, -2], [2, 3], [-2, -3], [3, 1], [-3, -1], [4, -1], [-4, 1]])
  run1 "dup-lit-occ" (mkF [[1], [-1, -1, 2], [-2, -2, 3]])
#eval edgeMain
