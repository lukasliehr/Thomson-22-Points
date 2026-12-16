import os
import numpy as np
from core import mat

def factor(z,n,bits):
    w,v=np.linalg.eigh(mat(z,n))
    keep=w>float(os.getenv('DROP','0'))
    Y=v[:,keep]*np.sqrt(w[keep])
    if not Y.size:return []
    a=np.rint(np.linalg.qr(Y.T,mode='r').T*2**bits)
    assert np.max(abs(a))<2**62
    return a[:,np.any(a,axis=0)].astype(np.int64).tolist()
