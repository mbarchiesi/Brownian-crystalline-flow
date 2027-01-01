#!/bin/sh
# Use a clean Linux checkout. Keep Comparator's sandbox enabled.
set -eu
cd "$(dirname "$0")/.."
if [ "$(uname -s)" != Linux ] || ! command -v bwrap >/dev/null 2>&1; then
  echo 'Run this comparison on Linux with Bubblewrap installed.' >&2
  exit 2
fi
if [ -e .lake ] || [ -L .lake ]; then
  echo 'Use a fresh checkout with no pre-existing lean/.lake directory.' >&2
  exit 2
fi
exec lake comparator --config comparator.json --paranoid
