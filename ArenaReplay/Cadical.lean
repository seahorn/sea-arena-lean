-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# Finding CaDiCaL

Untrusted glue of `sea-arena-vcheck` and `sea-arena-solve`: where the SAT
solver binary is. Nothing here is used by a theorem; the solver's answers
are checked (a refutation by the LRAT checker, a model by evaluation).

The order:

1. `SEA_ARENA_CADICAL` (`ARENA_CADICAL`, the name of the first release,
   when that is not set): when set, the path must exist, else an error;
2. `cadical` next to the running executable;
3. the toolchain's `cadical` (`$ELAN_HOME`, else `$HOME/.elan`);
4. `cadical` on `PATH`.
-/

namespace ArenaReplay

/-- The CaDiCaL to run and how it was found: `env`, `exe-dir`, `toolchain`
or `path`. Throws when `SEA_ARENA_CADICAL` names a file that does not
exist. -/
def findCadical : IO (String × String) := do
  let envVar := match (← IO.getEnv "SEA_ARENA_CADICAL") with
    | some p => some ("SEA_ARENA_CADICAL", p)
    | none => none
  let envVar ← match envVar with
    | some e => pure (some e)
    | none => pure ((← IO.getEnv "ARENA_CADICAL").map ("ARENA_CADICAL", ·))
  if let some (name, p) := envVar then
    if p.isEmpty || !(← System.FilePath.pathExists p) then
      throw <| IO.userError s!"{name} is set to '{p}', which does not exist"
    return (p, "env")
  try
    if let some d := (← IO.appPath).parent then
      let p := (d / "cadical").toString
      if ← System.FilePath.pathExists p then return (p, "exe-dir")
  catch _ => pure ()
  let elan ← match (← IO.getEnv "ELAN_HOME") with
    | some e => pure (some e)
    | none => pure ((← IO.getEnv "HOME").map (· ++ "/.elan"))
  if let some e := elan then
    let p := s!"{e}/toolchains/leanprover--lean4---v{Lean.versionString}/bin/cadical"
    if ← System.FilePath.pathExists p then return (p, "toolchain")
  return ("cadical", "path")

/-- How the last `cadicalPath` found it (`none`: not looked up). -/
initialize cadicalHow : IO.Ref (Option String) ← IO.mkRef none

/-- The path of the CaDiCaL to run; records how it was found in
`cadicalHow`. -/
def cadicalPath : IO String := do
  let (p, how) ← findCadical
  cadicalHow.set (some how)
  return p

/-- The line `cadical: <how>` once CaDiCaL was looked up, else none. -/
def cadicalLine : IO (Option String) :=
  return (← cadicalHow.get).map ("cadical: " ++ ·)

end ArenaReplay
