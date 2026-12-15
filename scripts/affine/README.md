# Additional application of the ordinary Chowla proof

The [application](LocalAffine.lean.in) uses the pinned proof from
[quartic-liouville-below-half-lean](https://github.com/Vulkin-prog/quartic-liouville-below-half-lean/tree/391057a40e2a72ee0b917a390eaf07275331efa1/scripts/chowla).
That project combines Vlado Vojdanovski's proof under the primitive Dirichlet
hypothesis with the proof of that hypothesis in binary-goldbach-chowla.
See its [credits and revisions](https://github.com/Vulkin-prog/quartic-liouville-below-half-lean/blob/391057a40e2a72ee0b917a390eaf07275331efa1/scripts/chowla/NOTICE).
The libraries use Apache-2.0. All builds here use Lean v4.37.0-rc2 and
the same pinned Mathlib.

An existing build of the two external libraries can be shared between papers.
To prepare a new build, run the following commands from this repository root.
Use Git, Python 3.10 or newer and a machine with symlink support and enough
space and memory for two large Lean libraries.

```sh
lake exe cache get
lake build
git clone https://github.com/Vulkin-prog/quartic-liouville-below-half-lean.git .lake/quarter
git -C .lake/quarter checkout --detach 391057a40e2a72ee0b917a390eaf07275331efa1
(
  cd .lake/quarter
  lake exe cache get
  lake build
  lake env python3 -B scripts/chowla/build.py --jobs 2
  lake env python3 -B scripts/chowla/bridge.py
)
lake env python3 -B scripts/affine/verify.py .lake/quarter
```

For an existing proof build, replace `.lake/quarter` in the last command with
the checkout path. If the proof used nondefault work directories, give the
same absolute `--work` and `--grh-work` paths. The verifier checks the pinned
scripts and manifests, checks the proof sources against the successful build,
elaborates the local application with `lean --trust=0`, checks every named
theorem for extra axioms and replays the application with `leanchecker`.
The proof project offers an additional `--fresh` option for its bridge step.

The generated report is `.lake/affine/report.json`.
[Recorded verification](../../docs/affine.json) concerns this additional
build. The ordinary Palomar comparator runs independently of it.
