#!/usr/bin/env python3
"""Re-elaborate every local module from scratch and check its axioms.

Pass --packages PATH to use an existing Lake package directory with built
dependencies. No changes are made to the prebuilt packages.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, default=ROOT/'.lake/packages')
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    packages = args.packages.resolve()
    if not (packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
        parser.error("Build Mathlib first with lake exe cache get, or point --packages at a built checkout")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())['packages']
    libs = [packages/p['name']/'.lake/build/lib/lean' for p in manifest]
    for dep in manifest:
        d = packages/dep['name']
        if (d/'.git').exists():
            head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=d,text=True).strip()
            if head != dep['rev']:
                raise SystemExit(f"Revision mismatch for {dep['name']}")
            print("Pinned",dep['name'],head,flush=True)
        else:
            print("No git metadata for",dep['name'],flush=True)
    files = [ROOT/'TwoPoint.lean', *sorted((ROOT/'TwoPoint').glob('*.lean'))]
    mods = {'.'.join(f.relative_to(ROOT).with_suffix('').parts): f.relative_to(ROOT) for f in files}
    deps = {k: set(re.findall(r'^import (TwoPoint[.\w]*)', (ROOT/f).read_text(), re.M))
            for k, f in mods.items()}
    def source_digest():
        digest = hashlib.sha256()
        for f in sorted(files+[ROOT/'Audit.lean',ROOT/'lean-toolchain',ROOT/'lakefile.toml',
                               ROOT/'lake-manifest.json',ROOT/'verify.py']):
            digest.update(str(f.relative_to(ROOT)).encode()+b'\0'+f.read_bytes()+b'\0')
        return digest.hexdigest()
    before = source_digest()
    closure = {'TwoPoint'}
    while True:
        more = set().union(*(deps[k] for k in closure)) - closure
        if not more:
            break
        closure |= more
    if closure != mods.keys():
        raise SystemExit("Missing root imports: " + str(set(mods)-closure))
    print(subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix='two-point-') as tmp:
        target = Path(tmp)
        (target/'TwoPoint').mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp]+[str(p) for p in libs if p.is_dir()]))
        def build(name):
            f = mods[name]
            out = (target/f).with_suffix('.olean')
            subprocess.run(['lean','-DwarningAsError=true','-o', str(out),str(f)],
                           cwd=ROOT, env=env, check=True)
            return name
        done = set()
        # Prefer the longest remaining dependency chains when a worker frees up.
        remaining = set(mods)
        users = {k: {m for m in mods if k in deps[m]} for k in mods}
        height = {}
        def depth(k):
            if k not in height:
                height[k] = 1 + max((depth(x) for x in users[k]),default=0)
            return height[k]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            active = set()
            while remaining or active:
                ready = sorted((k for k in remaining if deps[k] <= done),
                               key=lambda k: (-depth(k), k))
                for k in ready[:args.jobs-len(active)]:
                    remaining.remove(k)
                    active.add(pool.submit(build,k))
                if not active:
                    raise RuntimeError("Cyclic module dependency")
                complete, active = wait(active, return_when=FIRST_COMPLETED)
                for future in complete:
                    k = future.result()
                    done.add(k)
                    print('Checked', k, flush=True)
        subprocess.run(['lean','-DwarningAsError=true','Audit.lean'], cwd=ROOT, env=env, check=True)
    if source_digest() != before:
        raise SystemExit("Project sources changed during verification")
    print('Source SHA-256', before)
    print('PASS')

if __name__ == '__main__':
    main()
