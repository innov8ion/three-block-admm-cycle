#!/usr/bin/env bash
set -euo pipefail

# Judge Solution against Challenge the way Palomar does: with the `lake
# comparator` that ships in this project's own toolchain, replaying the proof
# through Lean's kernel and the toolchain's bundled independent kernels
# (NanoDa and con-ron). Nothing is built from a pin; everything that judges
# comes from `lean-toolchain`, which Palomar requires to be v4.35.0-rc2 or
# later.
#
# Usage: verify-comparator.sh [--kernels "nanoda con-ron"]
#
# By default both independent kernels run, next to Lean's own. `--kernels`
# picks a subset, so that the kernels can be run as separate jobs. Palomar
# requires Lean's kernel and NanoDa; con-ron is optional there, and on this
# proof it does not finish in a practical time (see the README).
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

kernels="nanoda con-ron"
while [ $# -gt 0 ]; do
  case "$1" in
    --kernels)
      if [ $# -lt 2 ]; then
        echo "error: --kernels needs a value, such as \"nanoda\" or \"nanoda con-ron\"" >&2
        exit 2
      fi
      kernels=$2
      shift 2
      ;;
    *)
      echo "usage: $0 [--kernels \"nanoda con-ron\"]" >&2
      exit 2
      ;;
  esac
done

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

# Palomar ignores `enable_nanoda` and rejects `external_kernels` in a submitted
# comparator.json: it registers the toolchain's bundled kernels itself. This
# generated copy does the same, so the local check judges as the registry does.
config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" "$kernels" <<'PY'
import json
import pathlib
import sys

source, destination, prefix, kernels = sys.argv[1:]
binaries = {"nanoda": "nanoda_bin", "con-ron": "con-ron"}
selected = kernels.split()
unknown = [name for name in selected if name not in binaries]
if unknown or not selected or len(set(selected)) != len(selected):
    print(f"error: --kernels takes one or both of {sorted(binaries)}, got {kernels!r}", file=sys.stderr)
    raise SystemExit(2)
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {name: [f"{prefix}/bin/{binaries[name]}"] for name in selected}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

echo "Independent kernels in this run, next to Lean's own: $kernels"
lake exe cache get
lake comparator --config "$config"
