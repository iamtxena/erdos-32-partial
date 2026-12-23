"""Round-6 audit, written from the definition only (imports nothing from verify.py, uses no lemma).
1. sieve-based check of every claimed witness: covers [2,M], and does NOT cover M+1 (so the listed M is that set's true reach);
2. threshold arithmetic for f(N); 3. lower bounds for small k by a search whose only bound is |U| <= sum of the r largest gains."""
import json,sys
L=1300; s=bytearray([1])*(L+1); s[0:2]=b'\0\0'
for i in range(2,37):
    if s[i]: s[i*i::i]=bytes(len(range(i*i,L+1,i)))
P=[i for i in range(L+1) if s[i]]
T={int(k):(v['M'],v['A']) for f in('table.json','deep.json') for k,v in json.load(open(f)).items()}
X=[(w['N'],w['A']) for w in json.load(open('extra_witnesses.json'))]
def reach(A):
    c={p+a for p in P for a in A}; n=2
    while n in c: n+=1
    return n-1
bad=0
for k,M,A in [(k,*T[k]) for k in sorted(T)]+[(len(A),M,A) for M,A in X]:
    r=reach(A); ok=len(set(A))==k and min(A)>=0 and r==M; bad+=not ok
    print(f'witness k={k} claimed {M} true reach {r}',ok)
M={k:T[k][0] for k in T}; M[0]=1; f=lambda N:min([k for k in M if M[k]>=N],default=16)
assert [M[k] for k in sorted(M)]==sorted(set(M.values()))
print('f:',{N:f(N) for N in(128,256,512,802,803,958,959)})
def cover(N,k):
    C=[sum(1<<(p+a) for p in P if p+a<=N) for a in range(N-1)]
    nodes=0
    def rec(U,r,live):
        nonlocal nodes; nodes+=1
        if not U: return True
        if not r: return False
        g=[(a,(C[a]&U).bit_count()) for a in live]; g=[(a,x) for a,x in g if x]
        if sum(sorted((x for _,x in g),reverse=True)[:r])<U.bit_count(): return False
        L=[a for a,_ in g]; best=None; V=U
        while V:
            b=V&-V; V^=b; c=[a for a in L if C[a]&b]
            if best is None or len(c)<len(best): best=c
        L=set(L)
        for a in best:
            L.discard(a)
            if rec(U&~C[a],r-1,L): return True
        return False
    return rec((1<<(N+1))-4,k,range(N-1)),nodes
for k in range(1,int(sys.argv[1])+1):
    a,b=cover(M[k],k),cover(M[k]+1,k); ok=a[0] and not b[0]; bad+=not ok
    print(f'search k={k}: [2,{M[k]}] {a}, [2,{M[k]+1}] {b}',ok,flush=True)
print('AUDIT','FAILED' if bad else 'PASSED'); sys.exit(bool(bad))
