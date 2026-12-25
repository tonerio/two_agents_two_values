#!/usr/bin/env bash
# Copyright (c) 2026 Tonerio Research. Released under Apache 2.0 license (see LICENSE).
# Full verification: build, axiom audit, sanity checks, the explicit rule, leanchecker, and
# Comparator with all bundled kernels. Extra arguments are passed to `lake comparator`.
# With SMALL_CASES=1 the theorem on at most eight goods is compared as well. One of the kernels
# needs several hours for its tables.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build --wfail
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/NonVacuity.lean
python3 explicit/explicit_rule.py --lean BivaluedImpossibility/SmallCases.lean

# One module per call: leanchecker 4.36.0 crashes on multi-module invocations.
for file in $(find BivaluedMatroidRigidity BivaluedImpossibility -name '*.lean' | LC_ALL=C sort) \
    Challenge.lean; do
  module=${file%.lean}
  module=${module//\//.}
  lake env leanchecker "$module"
  echo "leanchecker ok: $module"
done

# --paranoid runs leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron in addition
# to Lean's default kernel.
lake comparator --config comparator.json --paranoid "$@"
if [ "${SMALL_CASES:-0}" = 1 ]; then
  lake comparator --config comparator_small_cases.json --paranoid "$@"
fi
