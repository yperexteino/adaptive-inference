#!/usr/bin/env bash
# Build both packages, run their tests and repeat the finite computations.
# With --core the optimization package is left out and Mathlib is not needed.
set -euo pipefail

core_only=false
case "${1:-}" in
  "") ;;
  --core) core_only=true ;;
  *) echo "usage: bash scripts/verify_all.sh [--core]" >&2; exit 2 ;;
esac

cd "$(dirname "$0")/.."

step() { printf '\n== %s\n' "$1"; }

step "README"
python3 scripts/check_readme.py

step "Core package"
lake build --wfail
lake test

step "Finite computations"
python3 scripts/fixed_points.py
python3 scripts/sensor_game.py 4 1 6
python3 scripts/sensor_game.py 4 1 6.01

if [ "$core_only" = true ]; then
  printf '\nThe core package passed. The optimization package was not checked.\n'
  exit 0
fi

step "Optimization package"
cd optimization
lake exe cache get
lake build --wfail
lake test

printf '\nAll checks passed.\n'
