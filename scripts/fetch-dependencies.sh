#!/usr/bin/env bash
# Download the compiled categorification-lean, lie-lean, string-diagrams-lean and dg-lean at the pinned
# revisions, instead of compiling them.  Run from the repository root after `lake exe cache get`.
#
# This project's own release has just the modules it imports (scripts/pack-dependencies.py makes it).  If
# that is not available, the whole library is downloaded from categorification-lean's CI, which keeps only
# recent builds and unpacks to about 35 GB.  Lake checks every file against the sources and rebuilds what
# does not match.
set -euo pipefail
fetch=.lake/packages/Categorification/scripts/build-cache/fetch.sh
[ -f "$fetch" ] || { echo "Run 'lake exe cache get' first." >&2; exit 1; }
ours=https://github.com/bwebste/KleshchevMartinLean/releases/download/build-cache
BUILD_CACHE_URL="$ours" bash "$fetch" 2>/dev/null || bash "$fetch"
