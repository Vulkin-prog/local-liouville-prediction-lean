#!/usr/bin/env python3
"""Replay one arithmetic application after building the pinned ordinary Chowla proof."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = 'LocalAffine'
NS = 'LocalPrediction'
PIN = '391057a40e2a72ee0b917a390eaf07275331efa1'
URL = 'https://github.com/Vulkin-prog/quartic-liouville-below-half-lean'
ALLOWED = {'Classical.choice', 'Quot.sound', 'propext'}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify(condition, error):
    if not condition:
        raise RuntimeError(error)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('checkout',type=Path,help='quartic-liouville-below-half-lean root')
    cli.add_argument('--work',type=Path)
    cli.add_argument('--grh-work',type=Path)
    args = cli.parse_args()
    checkout = args.checkout.resolve()
    scripts = checkout/'scripts/chowla'
    for f in ['build.py','bridge.py','chowla.json','grh.json','ZeroBridge.lean.in',
              'GRHBridge.lean.in','Unconditional.lean.in','Application.lean.in']:
        src = subprocess.check_output(['git','show',PIN+':scripts/chowla/'+f],cwd=checkout)
        verify((scripts/f).read_bytes()==src, 'Wrong revision of '+f)
    # Only load the exact two scripts verified above.
    sys.path.insert(0, str(scripts))
    import bridge
    work = (args.work or bridge.WORK).resolve()
    grh = (args.grh_work or bridge.GRH).resolve()
    top = work/'checked'
    report = json.loads((top/'report.json').read_text())
    verify(report['status']=='accepted' and report['lean']=='v4.37.0-rc2', 'Need a passing build')
    verify(report['ports']==bridge.check_sources(work,grh),'Inconsistent module manifests')
    for f in bridge.JOIN:
        obj = top/'proofs'/(f+'.olean')
        src = top/(f+'.lean')
        verify(digest(src)==digest(scripts/(f+'.lean.in'))==report['source_sha256'][f],
               'Different source for '+f)
        verify(obj.stat().st_mtime_ns>=src.stat().st_mtime_ns,'Rebuild '+f)
    # Keep the same partial interpreter path as the joined proof. All kernel data is used.
    out = ROOT/'.lake/affine'
    out.mkdir(parents=True, exist_ok=True)
    roots = [out, top/'lib',top/'proofs',grh/'build']
    roots += [Path(x).resolve() for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str,roots))
    src = out/(NAME+'.lean')
    src.write_bytes((HERE/(NAME+'.lean.in')).read_bytes())
    subprocess.run(['lean','--trust=0',*bridge.OPTIONS,'-o',NAME+'.olean',src.name],cwd=out,check=True)
    names = [NAME+'.'+n for n in re.findall(r'^theorem (\w+)',src.read_text(),re.M)]
    verify(names,'No declarations to audit')
    deps = bridge.axioms(out,NAME,names)
    verify(all(set(v)<=ALLOWED for v in deps.values()), 'Unexpected axiom')
    cmd = ['leanchecker','--verbose',NAME]
    subprocess.run(cmd,cwd=out,check=True)
    project = {str(f.relative_to(ROOT)):digest(f) for f in sorted((ROOT/NS).rglob('*.lean'))}
    result = dict(lean=report['lean'],mathlib=report['mathlib'],proof=URL+'/tree/'+PIN,
                  ports=report['ports'],proof_sha256=report['source_sha256'],
                  project_sha256=project,application_sha256=digest(src),axioms=deps,
                  replay=cmd,scope='Additional arithmetic application outside the Palomar comparison.',
                  status='accepted')
    (out/'report.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Checked',len(deps),'theorems. See .lake/affine/report.json')


if __name__ == '__main__':
    main()
