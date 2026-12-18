#!/usr/bin/env bash
set -euo pipefail
waterfall_lib=$(realpath "$1")
cd -- "$(dirname -- "$0")/../.."
lake build Lithium LithiumBench.Probe
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir:$PWD/.lake/build/lib/lean:$waterfall_lib"
lean -o "$build_dir/Prototype.olean" experiments/induction/Prototype.lean
lean experiments/induction/Demo.lean
