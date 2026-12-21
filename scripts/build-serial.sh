#!/usr/bin/env bash
set -euo pipefail

# Build the library in dependency order (scripts/modules.txt), one module at a time, then the rest (Challenge, Solution).
# The kernel certificates of the builds and cage graphs are heavy; `lake build` alone would start several side by side.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
total=$(wc -l < scripts/modules.txt)
count=0
while IFS= read -r modules; do
  count=$((count + 1))
  start=$(date +%s)
  # shellcheck disable=SC2086
  lake build $modules
  echo "PROGRESS $count/$total ${modules##* } $(( $(date +%s) - start ))s"
done < scripts/modules.txt
lake build
