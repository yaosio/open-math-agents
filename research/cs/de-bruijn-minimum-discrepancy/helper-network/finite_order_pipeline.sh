#!/usr/bin/env bash
set -euo pipefail
export DB_EXTRA_BLOCK_SUFFIX=43304:3
export DB_CACHE_ROOTS=1
export PYTHONUNBUFFERED=1
N=$1
cd core
python db_symbolic_five_core.py "$N"
cd ..
for f in roots_components.py connect_root_components.py halo_connect.py connect_core_forced.py attach_exceptions.py; do echo "=== $f N=$N"; python "$f" "$N"; done
python - "$N" <<'PY'
import json,sys
n=sys.argv[1];d=json.load(open(f'exception-attached-{n}.json'));print('exception residual',len(d['miss']))
PY
if python - "$N" <<'PY'
import json,sys
sys.exit(not bool(json.load(open(f'exception-attached-{sys.argv[1]}.json'))['miss']))
PY
then python resolve_residual.py "$N"; fi
for f in cover_boundary.py build_terminal.py; do echo "=== $f N=$N"; python "$f" "$N"; done
python verify_terminal.py "terminal-seed-$N.json.gz"
sha256sum "terminal-seed-$N.json.gz" > "terminal-seed-$N.sha256"
