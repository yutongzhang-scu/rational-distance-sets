#!/usr/bin/env sh
set -eu
project_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$project_root"
case "$*" in
  ""|--offline) ;;
  *) echo 'Usage: sh scripts/check.sh [--offline]' >&2; exit 2 ;;
esac
before=$(git hash-object --no-filters lake-manifest.json)
grep -q 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7' lake-manifest.json
test "$(tr -d '\r\n' < lean-toolchain)" = "leanprover/lean4:v4.24.0"
lean_version=$(lean --version)
printf '%s\n' "$lean_version"
case "$lean_version" in
  "Lean (version 4.24.0,"*) ;;
  *) echo 'Unexpected Lean version' >&2; exit 1 ;;
esac
if grep -RInE --include='*.lean' '\b(sorry|admit|sorryAx)\b' RationalDistance ./*.lean; then
  echo 'Proof placeholder found' >&2
  exit 1
fi
pattern='^[[:space:]]*((private|public)[[:space:]]+)?axiom[[:space:]]'
if grep -RInE --include='*.lean' "$pattern" RationalDistance RationalDistance.lean Audit*.lean; then
  echo 'Unexpected external declaration' >&2
  exit 1
fi
test "$(grep -cE "$pattern" WithExternal.lean)" = 12
if [ "$*" != "--offline" ]; then lake exe cache get; fi
lake build RationalDistance RationalDistance.Audit WithExternal
lake env lean -DautoImplicit=false Audit.lean
lake env lean -DautoImplicit=false AuditExternal.lean
test "$before" = "$(git hash-object --no-filters lake-manifest.json)"
echo 'PASS. Both axiom audits and the lockfile check succeeded.'
