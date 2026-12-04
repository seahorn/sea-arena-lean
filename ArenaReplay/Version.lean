-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-
The release version and the versions of the formats the tools read
(docs/Format.md). Printed by
every executable's `--version`. Keep `version` equal to lakefile.toml's.
-/
namespace ArenaReplay

def version : String := "0.1.0"

/-- The header line of an arena log, a term file and an elaborated log. -/
def formats : String :=
  "accepts: arena logs {\"t\":\"arena\",\"version\":1}, term files 'sea-terms 1', " ++
  "elaborated logs {\"t\":\"arena-elab\",\"version\":1}"

/-- The text of `TOOL --version`. -/
def versionText (tool : String) : String :=
  s!"{tool} {version} (sea-arena-lean)\n{formats}\n"

end ArenaReplay
