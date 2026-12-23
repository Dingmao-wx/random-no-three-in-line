"""Small m=n smoke experiment, not a total-variation estimate."""
from pathlib import Path
from random import Random
import sys
if not Path(__file__).with_name('sample_grid.py').exists():
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from sample_grid import sample, classify


def experiment(n, trials, seed):
    r = Random(seed)
    raw = filled = 0
    for _ in range(trials):
        S = {divmod(x,n) for x in r.sample(range(n*n),n)}
        raw += not classify(n,S)[0]
        result = sample(n,n,0,r)
        if result is not None:
            sites, isolated = result
            if len(sites)!=n or isolated:
                raise AssertionError('wrong output size or label')
            filled += 1
    return raw,filled


if __name__=='__main__':
    print('n, ordinary samples with zero isolates, successful one-pass trials (100 each)')
    for n in (32,64,128):
        print(n,*experiment(n,100,522))
