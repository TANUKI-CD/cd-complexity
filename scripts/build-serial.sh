#!/usr/bin/env bash
# Run the usual Lake build with at most one Lean compiler at a time.
# Linux, Bash and util-linux flock. Pass targets as for lake build.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v flock >/dev/null
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=16384
export MALLOC_ARENA_MAX=2 MIMALLOC_ARENA_RESERVE=64M
ulimit -c 0
# Address-space ceilings in KiB. Keep the compiler ceiling available as
# the hard limit while using the smaller soft limit for the Lake driver.
ulimit -v 25000000
ulimit -Sv 3050000

CD_LEAN_PREFIX=$(lean --print-prefix)
export CD_LEAN_PREFIX
mkdir -p .lake
shim=$(mktemp -d "$PWD/.lake/serial.XXXXXXXX")
trap 'rm -r -- "$shim"' EXIT
mkdir "$shim/bin"
for dir in lib share include src; do
  ln -s "$CD_LEAN_PREFIX/$dir" "$shim/$dir"
done
for tool in "$CD_LEAN_PREFIX"/bin/*; do
  case ${tool##*/} in
    lean|leanir) ;;
    *) ln -s "$tool" "$shim/bin/" ;;
  esac
done

# Lake can schedule independent subprocesses even with one runtime thread.
# Hold the lock across exec. Only the lock holder raises its soft limit.
export CD_LEAN_LOCK="$PWD/.lake/serial-lean.lock"
cat > "$shim/bin/lean" <<'SH'
#!/usr/bin/env bash
set -eu
exec 8>> "$CD_LEAN_LOCK"
flock --exclusive 8
ulimit -Sv 25000000
# Allow proof tasks inside a single compiler to share imports.
for arg in "$@"; do
  case "$arg" in
    *OAI/Computability/BorderVNP/*.lean)
      # Release unused address space before Lean writes the largest
      # calendar modules. Retained arenas can crowd out the output mapping.
      case "$arg" in
        */DiagonalCalendar*.lean|*/DiagonalOriginal*.lean)
          export MIMALLOC_DISALLOW_ARENA_ALLOC=1 MIMALLOC_ALLOW_THP=0 ;;
      esac
      if grep -Fxq 'set_option Elab.async true' "$arg"; then
        export LEAN_NUM_THREADS=3
      fi
      break ;;
  esac
done
export LEAN_SYSROOT="$CD_LEAN_PREFIX"
exec "$CD_LEAN_PREFIX/bin/${0##*/}" "$@"
SH
chmod +x "$shim/bin/lean"
ln -s lean "$shim/bin/leanir"
export LEAN_SYSROOT="$shim" LAKE_OVERRIDE_LEAN=true
"$CD_LEAN_PREFIX/bin/lake" --no-cache build "$@"
