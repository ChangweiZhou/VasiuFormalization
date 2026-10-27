"""One immutable focused Lean candidate, with fixed existing limits."""
import hashlib, json, os, pathlib, subprocess, sys, time
ROOT = pathlib.Path(__file__).resolve().parents[2]
source, name = pathlib.Path(sys.argv[1]), sys.argv[2]
OUT = ROOT / 'verification/restart3/probes'
OUT.mkdir(parents=True, exist_ok=True)
snapshot = OUT / (name + '.lean')
if snapshot.exists():
    raise SystemExit('Refusing to overwrite an immutable candidate; use a fresh name')
snapshot.write_bytes(source.read_bytes())
LEAN = ROOT / 'runtime-recovery/verified-toolchain/lean-4.28.0-linux/bin/lean'
PKGS = ROOT / '.lake/packages'
env = dict(os.environ)
env['LEAN_PATH'] = ':'.join([str(ROOT / '.lake/build/lib/lean')] +
    [str(p / '.lake/build/lib/lean') for p in PKGS.iterdir() if p.is_dir()])
cmd = ['timeout', '--kill-after=5s', '180', str(LEAN), '-j1', '-M6500',
       '-DmaxHeartbeats=200000', '-DsynthInstance.maxHeartbeats=20000', str(snapshot)]
log = OUT / (name + '.log')
start = time.monotonic()
with log.open('w') as f:
    result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
data = {'scope':'single immutable focused candidate after M99 executor reset',
    'name':name, 'source_sha256':hashlib.sha256(snapshot.read_bytes()).hexdigest(),
    'exit_code':result.returncode, 'elapsed_seconds':time.monotonic()-start,
    'command':cmd, 'log':str(log.relative_to(ROOT))}
(OUT / (name + '.json')).write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(data),flush=True)
print(log.read_text(),flush=True)
raise SystemExit(result.returncode)
