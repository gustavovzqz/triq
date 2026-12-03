#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

if [[ ${1:-} == --dry-run ]]; then
  action=(-print)
elif [[ $# -eq 0 ]]; then
  action=(-print -delete)
else
  printf 'Uso: %s [--dry-run]\n' "$0" >&2
  exit 2
fi

find . -type f ! -path './.git/*' \( \
  -name '*.vo' -o -name '*.vok' -o -name '*.vos' -o -name '*.vio' -o \
  -name '*.glob' -o -name '.*.aux' -o -name '*.v.d' -o \
  -name '*.v.timing' -o -name '*.v.before-timing' -o \
  -name '*.v.after-timing' -o -name '*.timing.diff' -o \
  -name '.Makefile.d' -o -name '.*.cache' -o -name 'native_compute_profile_*.data' \
\) "${action[@]}"
