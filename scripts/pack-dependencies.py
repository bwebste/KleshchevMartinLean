#!/usr/bin/env python3
"""Pack the compiled dependencies that this project imports, for its release `build-cache`.

Usage, from the root of a built checkout:  python3 -I scripts/pack-dependencies.py DEST

categorification-lean's own build cache holds every module of the library and unpacks to about
35 GB.  This project imports about a sixth of the modules, and Lake does not need the
`setup.json` files to reuse a build, so the archive made here is much smaller.  It has the
layout that categorification-lean's `scripts/build-cache/fetch.sh` expects.
"""
import hashlib, os, re, shutil, subprocess, sys

DEPS = ['Categorification', 'LieLean', 'StringDiagrams', 'DG']
OURS = ['KleshchevMartin', 'BrundanKleshchev', 'KleshchevMartinConjecture']
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)


def source(module):
    top = module.split('.')[0]
    base = '.' if top in OURS else os.path.join('.lake/packages', top)
    return os.path.join(base, module.replace('.', '/') + '.lean')


def closure():
    seen, stack = set(), list(OURS)
    while stack:
        m = stack.pop()
        if m in seen or m.split('.')[0] not in DEPS + OURS:
            continue
        seen.add(m)
        with open(source(m), encoding='utf-8') as f:
            stack += IMPORT.findall(f.read())
    return seen


def main():
    dest = sys.argv[1]
    os.makedirs(dest)
    used = closure()
    tree = os.path.join(dest, 'tree')
    for dep in DEPS:
        build = os.path.join('.lake/packages', dep, '.lake/build')
        out = os.path.join(tree, dep, '.lake/build')
        os.makedirs(out)  # fetch.sh wants the directory even when nothing in it is used
        found = set()
        for sub in ('lib/lean', 'ir'):
            for d, _, files in os.walk(os.path.join(build, sub)):
                rel = os.path.relpath(d, os.path.join(build, sub))
                for f in files:
                    module = os.path.normpath(os.path.join(rel, f.split('.')[0])).replace('/', '.')
                    if module not in used or f.endswith('.setup.json'):
                        continue
                    os.makedirs(os.path.join(out, sub, rel), exist_ok=True)
                    shutil.copy2(os.path.join(d, f), os.path.join(out, sub, rel, f))
                    if f.endswith('.olean'):
                        found.add(module)
        want = {m for m in used if m.split('.')[0] == dep}
        if want - found:
            sys.exit(f'{dep}: not built: {sorted(want - found)[:5]}')
        print(f'{dep}: {len(want)} modules')
    rev = subprocess.run(['git', '-c', 'safe.directory=*', '-C', '.lake/packages/Categorification',
                          'rev-parse', 'HEAD'], check=True, capture_output=True, text=True).stdout.strip()
    part = f'build-{rev}.tar.zst.00'
    subprocess.run(f'tar -cf - -C "{tree}" {" ".join(DEPS)} | zstd -q -T0 -15 -o "{dest}/{part}"',
                   shell=True, check=True)
    digest = hashlib.sha256()
    with open(os.path.join(dest, part), 'rb') as f:
        while block := f.read(1 << 20):
            digest.update(block)
    with open(os.path.join(dest, f'build-{rev}.sha256'), 'w') as f:
        f.write(f'{digest.hexdigest()}  {part}\n')
    shutil.rmtree(tree)
    print(f'{part}: {os.path.getsize(os.path.join(dest, part)) / 1e6:.0f} MB')


main()
