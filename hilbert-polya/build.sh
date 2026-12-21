#!/bin/sh
# Compiles the 65 top-level files this directory uses, then its five files, with Lean v4.34.1
# against a built checkout of https://github.com/openai/math (directory lean/).
#
#   OAI_LEAN=/path/to/openai-math/lean  [LEAN=/path/to/lean-4.34.1]  sh hilbert-polya/build.sh
#
# In that checkout run first:  lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$HERE")
OUT="$HERE/build"
mkdir -p "$OUT"
LP="$OAI_LEAN/.lake/build/lib/lean"
for p in "$OAI_LEAN"/.lake/packages/*; do
  [ -d "$p/.lake/build/lib/lean" ] && LP="$LP:$p/.lake/build/lib/lean"
done
LEAN=${LEAN:-lean}
ulimit -n 10000 2>/dev/null || true
"$LEAN" --version
for m in $(cat "$HERE/order.txt"); do
  echo "== $m"
  LEAN_PATH="$LP:$OUT" "$LEAN" --root="$ROOT" -o "$OUT/$m.olean" "$ROOT/$m.lean"
done
for m in MultOp HilbertPolya Arithmetic Fiber Density Symmetry Simple Gram Full Main Prime Space Transport PrimeOperator Spectrum; do
  echo "== hilbert-polya/$m"
  LEAN_PATH="$LP:$OUT" "$LEAN" --root="$HERE" -o "$OUT/$m.olean" "$HERE/$m.lean"
done
echo "BUILD OK"
