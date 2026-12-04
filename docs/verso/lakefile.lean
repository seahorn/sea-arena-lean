-- SPDX-FileCopyrightText: 2026 The sea-mlir Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lake
open Lake DSL

package seaArenaManual

-- Verso v4.35.0 is the release for Lean 4.35.0, the toolchain of
-- sea-arena-lean. It is fetched into this package's own .lake on the first
-- build; lake-manifest.json pins its revision and those of its
-- dependencies. To build against an existing Verso checkout without
-- network access, see README.md ("Local Verso checkout").
require verso from git "https://github.com/leanprover/verso.git" @ "304b8561790c50222551c937ce02928df0d5b445"
require «sea-arena-lean» from "../.."

@[default_target]
lean_lib Manual

lean_exe manual where
  root := `Main
  supportInterpreter := true
