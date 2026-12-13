#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
# Resolve Lake-relative environment paths while still in the Mathlib checkout.
base="$(pwd)"
old_ifs="$IFS"; IFS=:
paths=()
for path in ${LEAN_PATH:-}; do
  [[ "$path" = /* ]] || path="$base/$path"
  paths+=("$path")
done
IFS="$old_ifs"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$src/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$(IFS=:; echo "${paths[*]}")"
while IFS= read -r mod; do
  lean -j1 --trust=0 -DElab.async=false -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done < "$src/MODULES.txt"
