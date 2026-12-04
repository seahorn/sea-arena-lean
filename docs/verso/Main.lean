-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual

open Verso Doc Genre Manual

-- The pipeline picture (docs/assets/pipeline.svg) is copied the same way.
-- The logo (docs/assets/logo.svg) is copied next to index.html, shown in the
-- header and used as the favicon; theme.css, copied the same way and linked
-- last in <head>, gives the manual the colors and fonts of the sea-mlir
-- documentation. Paths are relative to this directory, where build.py runs
-- `lake exe manual`.
def main := manualMain (%doc Manual) (config := {
  emitTeX := false
  emitHtmlSingle := .immediately
  emitHtmlMulti := .no
  extraFilesHtml := [("../assets/logo.svg", "logo.svg"), ("../assets/pipeline.svg", "pipeline.svg"), ("theme.css", "theme.css")]
  logo := some "logo.svg"
  logoLink := some "./"
  extraHead := #[
    .tag "link" #[("rel", "icon"), ("type", "image/svg+xml"), ("href", "logo.svg")] .empty,
    .tag "link" #[("rel", "stylesheet"), ("href", "theme.css")] .empty]
})
