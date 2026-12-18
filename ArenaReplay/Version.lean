-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ArenaReplay.JsonLog
import ArenaReplay.Terms

/-
The release version and the versions of the formats the tools read
(docs/Format.md). Printed by
every executable's `--version`. Keep `version` equal to lakefile.toml's.
-/
namespace ArenaReplay

def version : String := "0.2.0"

/-- The headers of an arena log, a term file and an elaborated log that the
readers accept (`JsonLog.headerLayers`, `Terms.readL`): version 1, the
bit-vector core, or version 2 with its layers, `bv` among them. -/
def formats : String :=
  let ls := ", ".intercalate JsonLog.supportedLayers
  "accepts: arena logs {\"t\":\"arena\",\"version\":1} or " ++
  "{\"t\":\"arena\",\"version\":2,\"layers\":[...]}, " ++
  "term files 'sea-terms 1' or 'sea-terms 2 <layers>', " ++
  "elaborated logs {\"t\":\"arena-elab\",\"version\":1} or " ++
  "{\"t\":\"arena-elab\",\"version\":2,\"layers\":[...]}\n" ++
  (if Terms.termLayers == JsonLog.supportedLayers then s!"layers: {ls}"
   else s!"layers: {ls} (logs); {", ".intercalate Terms.termLayers} (term files)") ++
  " (what each tool reads of them: docs/Format.md, \"Versions and layers\")"

/-- The text of `TOOL --version`. -/
def versionText (tool : String) : String :=
  s!"{tool} {version} (sea-arena-lean)\n{formats}\n"

end ArenaReplay
