from utils import *
from fractions import Fraction as Q
import json
d=Path('../global')
data=json.loads((d/'poly.json').read_text())
p=np.zeros((2000,16))
for k,vs in data['table'].items():p[int(k),:len(vs)]=list(map(Q,vs))
B=float(Q(data['base']))
def getsolver(name):
 m=ct.CDLL('./'+name+'.so');m.mix.restype=ct.c_double
 m.mix.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int,ct.c_void_p,ct.c_double,ct.c_double]
 return m
def start(id):
 return np.fromfile(d/f'runs/3-part{id%12:02}.bin','d',count=1146,offset=8*1146*(id//12))
