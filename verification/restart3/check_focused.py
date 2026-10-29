"""Recheck ONLY the transitive project imports needed by one named milestone.

This is not a repository-wide build or semantic audit. Each named olean is
created solely for the next importer in this exact dependency closure.
"""
import hashlib, json, os, pathlib, re, subprocess, sys, time
ROOT = pathlib.Path(__file__).resolve().parents[2]
TARGET = sys.argv[1] if len(sys.argv) > 1 else 'RequestProject.Vasiu.AbelianCurveDifferentialDerivedObstruction'
OUT = ROOT / 'verification/restart3/checks'
OUT.mkdir(parents=True, exist_ok=True)
LEAN = ROOT / 'runtime-recovery/verified-toolchain/lean-4.28.0-linux/bin/lean'
PKGS = ROOT / '.lake/packages'
BUILD = ROOT / '.lake/build/lib/lean'
env = dict(os.environ)
env['LEAN_PATH'] = ':'.join([str(BUILD)] + [str(p / '.lake/build/lib/lean') for p in PKGS.iterdir() if p.is_dir()])
ordered, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    p = ROOT / (m.replace('.', '/') + '.lean')
    if not p.exists(): raise FileNotFoundError(p)
    for line in p.read_text().splitlines():
        if line.startswith('import '):
            for d in line[7:].split():
                if d.startswith('RequestProject.'): visit(d)
    ordered.append(m)
visit(TARGET)
(OUT / 'focused-order.json').write_text(json.dumps({'target': TARGET, 'modules': ordered}, indent=2)+'\n')
for m in ordered:
    p = ROOT / (m.replace('.', '/') + '.lean')
    dest = BUILD / (m.replace('.', '/') + '.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(p.read_bytes()).hexdigest()
    receipt = OUT / (m + '.json')
    if receipt.exists() and dest.exists():
        old = json.loads(receipt.read_text())
        if old.get('source_sha256') == digest and old.get('exit_code') == 0: continue
    # Fixed-cap guard for the particular source about to be compiled (not a global audit).
    for opt, bound in [('maxHeartbeats', 200000), ('synthInstance.maxHeartbeats', 20000)]:
        for match in re.finditer(r'set_option\s+' + re.escape(opt) + r'\s+(\d+)', p.read_text()):
            if int(match.group(1)) == 0 or int(match.group(1)) > bound:
                raise RuntimeError(f'{m}: source-local {opt}={match.group(1)} exceeds fixed {bound}; no compiler launched')
    cmd = ['timeout', '--kill-after=5s', '180', str(LEAN), '-j1', '-M6500', '-DmaxHeartbeats=200000', '-DsynthInstance.maxHeartbeats=20000', '-o', str(dest), str(p)]
    log = OUT / (m + '.log')
    start = time.monotonic()
    with log.open('w') as f: result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
    data = {'scope': 'rebuilt-focused-dependency-check-not-recovered415', 'baseline_commit': '8249b3218ce9966096a94438887cdf3ef49ab16c', 'target': TARGET, 'module': m, 'source_sha256': digest, 'exit_code': result.returncode, 'elapsed_seconds': time.monotonic()-start, 'command': cmd, 'log': str(log.relative_to(ROOT))}
    receipt.write_text(json.dumps(data, indent=2)+'\n')
    print(m, result.returncode, round(data['elapsed_seconds'], 2), flush=True)
    if result.returncode: sys.exit(result.returncode)

