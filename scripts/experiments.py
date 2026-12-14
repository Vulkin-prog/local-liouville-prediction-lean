"""Independent finite tests for the cube, recurrence and run estimates."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd
import json

def directions(a,k):
    return [i for i in range(k) if any(x^(1<<i) in a for x in a)]

def projects(a,k):
    return [(g, {x&g for x in a}) for g in range(1<<k) if g.bit_count() >= 2]

def full(p):
    return all(len(v)==4 for g,v in p if g.bit_count()==2)

def neighbours(p):
    return all(all(any(x^i in v for i in moves(g)) for x in v) for g,v in p)

def moves(g):
    while g:
        yield g&-g
        g &= g-1

def cubes(k):
    count=rich=sharp=seed=tight=0
    for m in range(1<<(1<<k)):
        a={x for x in range(1<<k) if m>>x&1}
        count+=1
        p=projects(a,k)
        if not full(p): continue
        if neighbours(p):
            rich+=1
            assert len(a)>=2*k
            sharp+=len(a)==2*k
        if len(directions(a,k))==k:
            seed+=1
            assert len(a)>=k+2
            tight+=len(a)==k+2
    return dict(subsets=count,all_projection_conditions=rich,at_2k=sharp,seed_conditions=seed,at_k_plus_2=tight)

def example(a):
    t=sum(a.values())
    assert all(2*sum(w for x,w in a.items() if x>>i&1)==t for i in range(4))
    p=projects(a,4)
    assert full(p)
    err=[sum(min(w,a.get(x^(1<<i),0)) for x,w in a.items() if not x>>i&1) for i in reversed(range(4))]
    prod=[]
    for i in reversed(range(4)):
        cnt=[[0,0],[0,0]]
        for x,w in a.items():
            cnt[(x&~(1<<i)).bit_count()%2][x>>i&1]+=w
        prod.append(str(Q(2*sum(min(row) for row in cnt),t)))
    return dict(unnormalised_errors=err,total=t,all_neighbours=neighbours(p),product_match=prod)

def runs(m):
    # Draw a total S, then randomise all sign vectors of that sum uniformly.
    # Exchangeability turns E S=0 and E S^2=m into centring and orthogonality.
    if m%2:
        c={m:Q(1,m+1),-1:Q(m,m+1)}
    else:
        c={m:Q(1,m+2),-2:Q(m,2*(m+2)),0:Q(1,2)}
    assert all(-m<=s<=m and (s-m)%2==0 for s in c)
    assert sum(c.values())==1 and sum(s*v for s,v in c.items())==0
    assert sum(s*s*v for s,v in c.items())==m and c[m]==Q(1,m+2-m%2)
    for s in range(-m,m+1,2):
        test=Q((1+s)**2-(1-m%2),(m+1)**2-(1-m%2))
        assert test>=int(s==m)

def states(W,T):
    P=2**W
    c=0
    for n in range(2**(P+T-1)):
        x=tuple(n>>j&1 for j in range(P+T-1))
        table={}
        for i in range(W,len(x)):
            q=x[i-W:i]
            if table.setdefault(q,x[i])!=x[i]:break
        else:
            c+=1
            y=x[P-1:]
            assert any(all(y[j]==y[j%p] for j in range(T)) for p in range(P//2+1,P+1))
    return dict(W=W,T=T,samples=2**(P+T-1),with_memory=c)

def rank(p):
    # Exact rank modulo a prime certifies a lower bound over the reals.
    Q=1000003
    r={}
    for d in range(1,p+1):
        for j in range(d):
            a=[int(t%d==j) for t in range(2*p*p)]
            for i in sorted(r):
                if a[i]:
                    z=a[i]
                    a=[(x-z*y)%Q for x,y in zip(a,r[i])]
            if any(a):
                i=next(i for i,v in enumerate(a) if v)
                z=pow(a[i],-1,Q)
                r[i]=[(x*z)%Q for x in a]
    assert len(r)==sum(gcd(i,j)==1 for i in range(1,p+1) for j in range(1,i+1))
    return dict(P=p,original=p*(p+1)//2,upper_half=sum(range(p//2+1,p+1)),totient=len(r))

def main():
    a={int(x,2):w for x,w in zip('0000 0001 1000 0100 0011 1110 1111'.split(),[1,1,2,2,2,1,3])}
    b={2*x+int(x.bit_count()>=2):1 for x in range(8)}
    x,y=map(example,(a,b))
    assert x['unnormalised_errors']==[1,1,1,2] and not x['all_neighbours']
    assert y['unnormalised_errors']==[2,2,2,0] and y['all_neighbours']
    assert y['product_match'][-1]=='1/2'
    for m in range(1,513):runs(m)
    print(json.dumps(dict(support={k:cubes(k) for k in range(2,5)},seven=x,majority=y,
        periodicity=[states(w,10) for w in range(4)],run_lengths=512,
        rank=[rank(p) for p in [1,2,3,4,8,12,16,24]]),indent=2))
if __name__=='__main__':main()
