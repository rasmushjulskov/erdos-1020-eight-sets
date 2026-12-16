#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAIN="$(tr -d '[:space:]' < "$ROOT/proof/lean-toolchain")"
MATHLIB_DIR="${1:?usage: install-lean.sh <mathlib-dir>}"

read -r EXPECTED_LEAN EXPECTED_COMMIT MATHLIB_REV < <(
  python3 -B -c "
import json, sys
m = json.load(open(sys.argv[1]))
print(m['lean'], m['lean_commit'], m['mathlib'])
" "$ROOT/proof/MODULES.json"
)

export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi

elan toolchain install "$TOOLCHAIN"
elan default "$TOOLCHAIN"

VERSION="$(lean --version)"
echo "$VERSION"
if [[ "$VERSION" != *"version ${EXPECTED_LEAN},"* ]] || [[ "$VERSION" != *"$EXPECTED_COMMIT"* ]]; then
  echo "ERROR: Unexpected Lean toolchain: $VERSION" >&2
  exit 1
fi

if [[ ! -d "$MATHLIB_DIR/.git" ]]; then
  git clone --filter=blob:none --no-checkout \
    https://github.com/leanprover-community/mathlib4.git "$MATHLIB_DIR"
fi
git -C "$MATHLIB_DIR" fetch --depth 1 origin "$MATHLIB_REV" 2>/dev/null || true
git -C "$MATHLIB_DIR" checkout --detach "$MATHLIB_REV"
git -C "$MATHLIB_DIR" diff --exit-code HEAD --

mapfile -t LIBS < "$ROOT/proof/MathlibModules.txt"
(
  cd "$MATHLIB_DIR"
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${LIBS[@]}" \
    || MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${LIBS[@]}"
)
git -C "$MATHLIB_DIR" diff --exit-code HEAD --
echo "Installed $TOOLCHAIN and fetched ${#LIBS[@]} pinned Mathlib modules at $MATHLIB_REV."
