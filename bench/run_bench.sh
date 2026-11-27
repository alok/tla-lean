#!/usr/bin/env bash
set -euo pipefail

# Benchmark tla-lean (native compiled binary) vs tla-ts (Node) using hyperfine.
# Follows CLAUDE.md Section E (benchmark-checklist):
#   1. Checks host load & CPU count
#   2. Verifies exact semantic parity (verdict, generated, distinct, depth) BEFORE timing
#   3. Runs >= 5 interleaved runs with warmup via hyperfine on compiled binaries only
#   4. Records JSON & Markdown summary under bench/results/

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

TLA_LEAN_BIN="${TLA_LEAN_BIN:-$REPO_ROOT/.lake/build/bin/tla-lean}"
TLA_TS_REF="${TLA_TS_REF:-/Users/alokbeniwal/.gemini/antigravity/scratch/tla-ts-ref}"
TLA_TS_CLI="${TLA_TS_CLI:-$TLA_TS_REF/packages/tla-ts/dist/cli.js}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR/results}"

SUITE="all"
WARMUP=3
RUNS=5
WORKERS="8"
ORACLE_ONLY=0
SKIP_PARITY=0

usage() {
  cat <<EOF
Usage: $(basename "$0") [options]

Options:
  --suite <tla-ts|core|all>  Benchmark suite (default: all)
  --warmup <N>               Hyperfine warmup runs (default: 3)
  --runs <N>                 Hyperfine timed runs (default: 5, min 5 recommended)
  --workers <N>              Multi-worker thread count for tla-lean (default: 8)
  --oracle-only              Benchmark and record tla-ts oracle baselines only
  --skip-parity              Skip parity check (not recommended)
  --out <DIR>                Output directory (default: bench/results)
  -h, --help                 Show this help
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --suite) SUITE="$2"; shift 2 ;;
    --warmup) WARMUP="$2"; shift 2 ;;
    --runs) RUNS="$2"; shift 2 ;;
    --workers) WORKERS="$2"; shift 2 ;;
    --oracle-only) ORACLE_ONLY=1; shift ;;
    --skip-parity) SKIP_PARITY=1; shift ;;
    --out) OUT_DIR="$2"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage; exit 2 ;;
  esac
done

for cmd in node hyperfine; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "ERROR: required command '$cmd' not found on PATH" >&2
    exit 2
  fi
done

if [[ ! -f "$TLA_TS_CLI" ]]; then
  echo "ERROR: tla-ts CLI not found at $TLA_TS_CLI (set TLA_TS_REF or TLA_TS_CLI)" >&2
  exit 2
fi

if [[ "$ORACLE_ONLY" -eq 0 && ! -x "$TLA_LEAN_BIN" ]]; then
  echo "ERROR: compiled tla-lean binary not found at $TLA_LEAN_BIN" >&2
  echo "Build first with: (cd $REPO_ROOT && lake build tla-lean)" >&2
  echo "Or pass --oracle-only to record tla-ts baselines." >&2
  exit 2
fi

mkdir -p "$OUT_DIR"

# Collect specs: "name|tla|cfg"
SPECS=()
if [[ "$SUITE" == "tla-ts" || "$SUITE" == "all" ]]; then
  for pair in \
    "Commit|$TLA_TS_REF/packages/tla-ts/benchmarks/commit/Commit.tla|$TLA_TS_REF/packages/tla-ts/benchmarks/commit/Commit.cfg" \
    "Philosophers|$TLA_TS_REF/packages/tla-ts/benchmarks/philosophers/Philosophers.tla|$TLA_TS_REF/packages/tla-ts/benchmarks/philosophers/Philosophers.cfg" \
    "Queue|$TLA_TS_REF/packages/tla-ts/benchmarks/queue/Queue.tla|$TLA_TS_REF/packages/tla-ts/benchmarks/queue/Queue.cfg"; do
    IFS='|' read -r _name _tla _cfg <<< "$pair"
    if [[ -f "$_tla" && -f "$_cfg" ]]; then
      SPECS+=("$pair")
    fi
  done
fi

if [[ "$SUITE" == "core" || "$SUITE" == "all" ]]; then
  for name in DieHard TwoPhaseCommit Peterson Bakery EWD840; do
    SPECS+=("$name|$SCRIPT_DIR/specs/$name.tla|$SCRIPT_DIR/specs/$name.cfg")
  done
fi

if [[ "${#SPECS[@]}" -eq 0 ]]; then
  echo "ERROR: no benchmark specs resolved for suite '$SUITE'" >&2
  exit 2
fi

CPUS="$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo unknown)"
echo "=== tla-lean vs tla-ts Benchmark Run ==="
echo "Date     : $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "Host     : $(uname -sm) ($CPUS CPUs)"
echo "Load     : $(uptime)"
echo "Node     : $(node --version)"
echo "Hyperfine: $(hyperfine --version)"
echo "Suite    : $SUITE (${#SPECS[@]} specs, warmup=$WARMUP, runs=$RUNS, workers=1 & $WORKERS)"
echo ""

# Extract (exit, verdict, generated, distinct, depth) from TLC/tla-ts/tla-lean stdout+stderr
parse_metrics() {
  node -e '
    const fs = require("fs");
    const exitCode = Number(process.argv[1]);
    const text = fs.readFileSync(process.argv[2], "utf8");
    const mStats = text.match(/(\d+)\s+states generated,\s+(\d+)\s+distinct states found/i);
    const mDepth = text.match(/depth of the complete state graph search is\s+(\d+)/i);
    let verdict = exitCode === 0 ? "ok" : "error";
    if (/Invariant .* is violated/i.test(text)) verdict = "invariant-violation";
    else if (/Deadlock reached/i.test(text)) verdict = "deadlock";
    else if (/Temporal properties were violated/i.test(text)) verdict = "liveness-violation";
    else if (/Model checking completed\. No error has been found/i.test(text)) verdict = "ok";
    const out = {
      exit: exitCode,
      verdict,
      generated: mStats ? Number(mStats[1]) : null,
      distinct: mStats ? Number(mStats[2]) : null,
      depth: mDepth ? Number(mDepth[1]) : null,
    };
    console.log(JSON.stringify(out));
  ' "$1" "$2"
}

SUMMARY_MD="$OUT_DIR/SUMMARY.md"
{
  echo "# tla-lean vs tla-ts Benchmark Summary"
  echo ""
  echo "- Date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "- Host: $(uname -sm), $CPUS CPUs, Node $(node --version)"
  echo "- Protocol: \`hyperfine --warmup $WARMUP --runs $RUNS\` (interleaved, compiled native binary, \`-fp 0 -seed 0\`)"
  echo ""
  if [[ "$ORACLE_ONLY" -eq 1 ]]; then
    echo "| Spec | Verdict | Generated | Distinct | Depth | tla-ts median (s) | tla-ts range (s) | Peak RSS (MiB) |"
    echo "| --- | --- | ---: | ---: | ---: | ---: | --- | ---: |"
  else
    echo "| Spec | Verdict | Distinct | tla-ts (s) | tla-lean 1w (s) | tla-lean ${WORKERS}w (s) | Peak RSS (TS / Lean MiB) | Speedup (best vs tla-ts) |"
    echo "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |"
  fi
} > "$SUMMARY_MD"

for entry in "${SPECS[@]}"; do
  IFS='|' read -r NAME TLA CFG <<< "$entry"
  echo "--- [$NAME] ---"

  # 1. Run oracle (tla-ts) for exact semantic metrics
  TS_OUT="$OUT_DIR/${NAME}.tla-ts.out"
  set +e
  node "$TLA_TS_CLI" -workers 1 -fp 0 -seed 0 -noGenerateSpecTE -config "$CFG" "$TLA" > "$TS_OUT" 2>&1
  TS_EC=$?
  set -e
  TS_JSON="$(parse_metrics "$TS_EC" "$TS_OUT")"
  echo "  tla-ts oracle : $TS_JSON"

  TS_VERDICT="$(node -e "console.log(JSON.parse(process.argv[1]).verdict)" "$TS_JSON")"
  TS_GEN="$(node -e "console.log(JSON.parse(process.argv[1]).generated ?? 'n/a')" "$TS_JSON")"
  TS_DIST="$(node -e "console.log(JSON.parse(process.argv[1]).distinct ?? 'n/a')" "$TS_JSON")"
  TS_DEPTH="$(node -e "console.log(JSON.parse(process.argv[1]).depth ?? 'n/a')" "$TS_JSON")"

  if [[ "$ORACLE_ONLY" -eq 0 && "$SKIP_PARITY" -eq 0 ]]; then
    for W in 1 "$WORKERS"; do
      LEAN_OUT="$OUT_DIR/${NAME}.tla-lean-${W}w.out"
      set +e
      "$TLA_LEAN_BIN" -workers "$W" -fp 0 -seed 0 -config "$CFG" "$TLA" > "$LEAN_OUT" 2>&1
      LEAN_EC=$?
      set -e
      LEAN_JSON="$(parse_metrics "$LEAN_EC" "$LEAN_OUT")"
      echo "  tla-lean (${W}w): $LEAN_JSON"
      node -e '
        const ts = JSON.parse(process.argv[1]);
        const ln = JSON.parse(process.argv[2]);
        const name = process.argv[3];
        const w = process.argv[4];
        const errs = [];
        if (ts.verdict !== ln.verdict) errs.push(`verdict mismatch: tla-ts=${ts.verdict} vs tla-lean=${ln.verdict}`);
        if (ts.verdict === "ok") {
          if (ts.distinct !== ln.distinct) errs.push(`distinct mismatch: tla-ts=${ts.distinct} vs tla-lean=${ln.distinct}`);
          if (ts.generated !== ln.generated) errs.push(`generated mismatch: tla-ts=${ts.generated} vs tla-lean=${ln.generated}`);
          if (ts.depth !== null && ln.depth !== null && ts.depth !== ln.depth) errs.push(`depth mismatch: tla-ts=${ts.depth} vs tla-lean=${ln.depth}`);
        }
        if (errs.length) {
          console.error(`PARITY FAILURE on ${name} (${w}w):\n  ` + errs.join("\n  "));
          process.exit(1);
        }
      ' "$TS_JSON" "$LEAN_JSON" "$NAME" "$W"
    done
  fi

  # 2. Timed hyperfine run (ignore-failure needed for intentional violation benchmarks like DieHard)
  HF_JSON="$OUT_DIR/hyperfine-${NAME}.json"
  IGNORE_FLAG=()
  if [[ "$TS_EC" -ne 0 ]]; then
    IGNORE_FLAG=(--ignore-failure)
  fi

  if [[ "$ORACLE_ONLY" -eq 1 ]]; then
    hyperfine --warmup "$WARMUP" --runs "$RUNS" "${IGNORE_FLAG[@]}" \
      --export-json "$HF_JSON" \
      -n "tla-ts (1w)" "node '$TLA_TS_CLI' -workers 1 -fp 0 -seed 0 -noGenerateSpecTE -config '$CFG' '$TLA'"
    ROW="$(node -e '
      const entry = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).results[0];
      const w = entry.summary?.time_wall_clock ?? entry;
      const rssBytes = entry.summary?.memory_peak_resident?.median;
      const rss = rssBytes != null ? (rssBytes / (1024 * 1024)).toFixed(1) : "n/a";
      console.log(`| ${process.argv[2]} | ${process.argv[3]} | ${process.argv[4]} | ${process.argv[5]} | ${process.argv[6]} | ${w.median.toFixed(4)} | ${w.min.toFixed(4)}–${w.max.toFixed(4)} | ${rss} |`);
    ' "$HF_JSON" "$NAME" "$TS_VERDICT" "$TS_GEN" "$TS_DIST" "$TS_DEPTH")"
    echo "$ROW" >> "$SUMMARY_MD"
  else
    hyperfine --warmup "$WARMUP" --runs "$RUNS" "${IGNORE_FLAG[@]}" \
      --export-json "$HF_JSON" \
      -n "tla-ts (1w)" "node '$TLA_TS_CLI' -workers 1 -fp 0 -seed 0 -noGenerateSpecTE -config '$CFG' '$TLA'" \
      -n "tla-lean (1w)" "'$TLA_LEAN_BIN' -workers 1 -fp 0 -seed 0 -config '$CFG' '$TLA'" \
      -n "tla-lean (${WORKERS}w)" "'$TLA_LEAN_BIN' -workers $WORKERS -fp 0 -seed 0 -config '$CFG' '$TLA'"
    ROW="$(node -e '
      const r = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).results;
      const wall = (e) => e.summary?.time_wall_clock ?? e;
      const rssMb = (e) => {
        const b = e.summary?.memory_peak_resident?.median;
        return b != null ? (b / (1024 * 1024)).toFixed(1) : "n/a";
      };
      const [ts, l1, lw] = r.map(wall);
      const best = Math.min(l1.median, lw.median);
      const speedup = (ts.median / best).toFixed(2) + "x";
      const fmt = (x) => `${x.median.toFixed(4)} (${x.min.toFixed(4)}–${x.max.toFixed(4)})`;
      const rss = `${rssMb(r[0])} / ${rssMb(r[1])}`;
      console.log(`| ${process.argv[2]} | ${process.argv[3]} | ${process.argv[4]} | ${fmt(ts)} | ${fmt(l1)} | ${fmt(lw)} | ${rss} | **${speedup}** |`);
    ' "$HF_JSON" "$NAME" "$TS_VERDICT" "$TS_DIST")"
    echo "$ROW" >> "$SUMMARY_MD"
  fi
done

echo ""
echo "=== Summary written to $SUMMARY_MD ==="
cat "$SUMMARY_MD"
