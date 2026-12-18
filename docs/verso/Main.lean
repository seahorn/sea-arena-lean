-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual

open Verso Doc Genre Manual

-- The pictures (docs/assets/pipeline.svg, chain.svg, trust.svg) are copied the same way.
-- The logo (docs/assets/logo.svg) is copied next to index.html, shown in the
-- header and used as the favicon; theme.css, copied the same way and linked
-- last in <head>, gives the manual the colors and fonts of the sea-mlir
-- documentation. Paths are relative to this directory, where build.py runs
-- `lake exe manual`.
def main := manualMain (%doc Manual) (config := {
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no
  extraFilesHtml := [("../assets/logo.svg", "logo.svg"), ("../assets/pipeline.svg", "pipeline.svg"), ("../assets/chain.svg", "chain.svg"),
    ("../assets/trust.svg", "trust.svg"), ("theme.css", "theme.css")]
  logo := some "logo.svg"
  logoLink := some "./"
  extraHead := #[
    .tag "link" #[("rel", "icon"), ("type", "image/svg+xml"), ("href", "logo.svg")] .empty,
    .tag "link" #[("rel", "stylesheet"), ("href", "theme.css")] .empty]
})
