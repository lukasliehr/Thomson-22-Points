"""Trial coordinates for choosing local expansion centers, used only in discovery."""
import numpy as np
from itertools import combinations
from scipy.optimize import minimize
from config import group,A,boxes

def embedding():
    edges=np.array([[(v>>i)&1 for i in range(22)] for v in A],float)
    I,J=np.triu_indices(22,1)
    g=np.array(boxes(),float)
    Y=np.linalg.eigh(np.diag(edges.sum(0))-edges)[1][:,1:4]
    Y/=np.linalg.norm(Y,axis=1,keepdims=True)
    for penalty in [5,30,200,1400,8000]:
        def loss(x):
            X=x.reshape(22,3)
            n=np.linalg.norm(X,axis=1,keepdims=True)
            P=X/n
            t=(P@P.T)[I,J]
            r=(2-2*t)**-.5
            d=t-np.clip(t,g[:,0]+.0001,g[:,1]-.0001)
            G=np.zeros((22,22))
            G[I,J]=G[J,I]=r**3+2*penalty*d
            b=G@P
            return r.sum()+penalty*d@d,((b-P*(P*b).sum(1)[:,None])/n).ravel()
        sol=minimize(loss,Y.ravel(),jac=True,method='BFGS',options={'gtol':1.e-10})
        Y=sol.x.reshape(22,3);Y/=np.linalg.norm(Y,axis=1,keepdims=True)
    return Y@Y.T

