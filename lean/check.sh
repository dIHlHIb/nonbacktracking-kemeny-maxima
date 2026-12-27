#!/bin/sh
set -eu
cd "$(dirname "$0")"
compiler=${LEAN:-lean}
export LEAN_NUM_THREADS=1
case "$(nice -n 15 "$compiler" --version)" in
  "Lean (version 4.19.0,"*) ;;
  *) echo "Use Lean 4.19.0" >&2; exit 1 ;;
esac

work=$(mktemp -d .replay.XXXXXX)
export LEAN_PATH="$work"
modules="Algebra Mass Upper Ends Necessity Converse Stability Graphs Difference Separation Weights Unit Degrees Blocks"
cleanup() {
  for m in $modules; do
    if [ -f "$work/$m.olean" ]; then unlink "$work/$m.olean"; fi
  done
  if [ -f "$work/report" ]; then unlink "$work/report"; fi
  rmdir "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
for m in $modules; do
  if ! nice -n 15 "$compiler" -j1 -o "$work/$m.olean" "$m.lean" >> "$work/report" 2>&1; then
    cat "$work/report" >&2
    exit 1
  fi
done
cat "$work/report"
diff -u AXIOMS.txt "$work/report"
