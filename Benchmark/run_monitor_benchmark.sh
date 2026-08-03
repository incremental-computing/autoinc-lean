#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

cd "$REPO_ROOT"

echo "[monitor] building benchmark executable"
lake build monitor_benchmark

echo "[monitor] running benchmark executable"
"$REPO_ROOT/.lake/build/bin/monitor_benchmark"

echo "[monitor] generating SVG figures"
python3 "$REPO_ROOT/Benchmark/Figs/build.py" \
  --input "$REPO_ROOT/data_10000.csv" \
  --outdir "$REPO_ROOT/Benchmark/Figs" \
  --prefix monitor

if command -v rsvg-convert >/dev/null 2>&1; then
  echo "[monitor] converting SVG figures to PDF"
  for name in \
    monitor_speedup \
    monitor_runtime \
    monitor_speedup_half \
    monitor_incremental_half
  do
    rsvg-convert -f pdf \
      -o "$REPO_ROOT/Benchmark/Figs/${name}.pdf" \
      "$REPO_ROOT/Benchmark/Figs/${name}.svg"
  done
else
  echo "[monitor] rsvg-convert not found; skipped PDF generation"
fi

echo "[monitor] wrote:"
echo "  $REPO_ROOT/data_10000.csv"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_speedup.svg"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_runtime.svg"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_speedup_half.svg"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_incremental_half.svg"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_speedup.pdf"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_runtime.pdf"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_speedup_half.pdf"
echo "  $REPO_ROOT/Benchmark/Figs/monitor_incremental_half.pdf"
